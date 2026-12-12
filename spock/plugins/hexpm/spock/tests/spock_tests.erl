-module(spock_tests).

-include_lib("eunit/include/eunit.hrl").
-include_lib("spock/include/spock.hrl").

spec_path() ->
    {ok, Cwd} = file:get_cwd(),
    filename:absname(filename:join([Cwd, "..", "..", "..", "examples", "stock_ledger.spock"])).

%% Simulated production module emitting via spock:emit_* (bridges to :telemetry when running).
ledger_new(Free) ->
    S = #{free => Free, held => 0},
    spock:emit_init(S),
    S.

ledger_reserve(#{free := F, held := H}) ->
    S = #{free => F - 1, held => H + 1},
    spock:emit_step(<<"reserve">>, S),
    S.

ledger_cancel(#{free := F, held := H}, DropCredit) ->
    NewFree = case DropCredit of true -> F; false -> F + 1 end,
    S = #{free => NewFree, held => H - 1},
    spock:emit_step(<<"cancel">>, S),
    S.

macro_healthy_run_passes_strict_defaults_test() ->
    Report = ?SPOCK(spec_path(), <<"conserved">>, fun() ->
        L0 = ledger_new(2),
        L1 = ledger_reserve(L0),
        ledger_cancel(L1, false)
    end),
    ?assertEqual(3, maps:get(matched, Report)),
    ?assertEqual(3, maps:get(states, Report)).

macro_strict_default_rejects_partial_coverage_test() ->
    ?assertError(
        {spock_conformance_error, _, #{exit_code := 16}},
        ?SPOCK(spec_path(), <<"conserved">>, fun() ->
            L0 = ledger_new(2),
            ledger_reserve(L0)
        end)
    ),
    %% Opting out with partial => true lets a partial scenario pass.
    Report = ?SPOCK(spec_path(), <<"conserved">>, #{partial => true}, fun() ->
        L0 = ledger_new(2),
        ledger_reserve(L0)
    end),
    ?assertEqual(2, maps:get(matched, Report)).

macro_dropped_credit_diverges_at_line_3_test() ->
    ?assertError(
        {spock_conformance_error, _, #{exit_code := 14, outcome := #{<<"kind">> := <<"diverges">>, <<"line">> := 3}}},
        ?SPOCK(spec_path(), <<"conserved">>, fun() ->
            L0 = ledger_new(2),
            L1 = ledger_reserve(L0),
            ledger_cancel(L1, true)
        end)
    ).

spawned_child_processes_route_to_owning_test_test() ->
    %% Parallel test processes must not cross-contaminate, while spawned
    %% children inherit their parent test's collector via OTP parent/callers.
    Self = self(),
    Spec = spec_path(),
    P1 = spawn_link(fun() ->
        P1Self = self(),
        Res = ?SPOCK(Spec, <<"conserved">>, fun() ->
            L0 = ledger_new(2),
            Child = spawn_link(fun() ->
                L1 = ledger_reserve(L0),
                P1Self ! {child_done, L1}
            end),
            receive {child_done, L1} ->
                _ = Child,
                ledger_cancel(L1, false)
            end
        end),
        Self ! {p1, maps:get(matched, Res)}
    end),
    P2 = spawn_link(fun() ->
        Res = ?SPOCK(Spec, <<"conserved">>, fun() ->
            L0 = ledger_new(2),
            L1 = ledger_reserve(L0),
            ledger_cancel(L1, false)
        end),
        Self ! {p2, maps:get(matched, Res)}
    end),
    _ = {P1, P2},
    receive {p1, M1} -> ?assertEqual(3, M1) after 5000 -> ?assert(false) end,
    receive {p2, M2} -> ?assertEqual(3, M2) after 5000 -> ?assert(false) end.

lost_unit_expect_does_not_mask_invariant_violation_test() ->
    T = spock:step(
        spock:step(spock:new(#{free => 2, held => 0}), <<"reserve">>, #{free => 1, held => 1}, []),
        <<"cancel">>,
        #{free => 1, held => 0},
        []
    ),
    {ok, Report} = spock:check(T, spec_path(), #{model => <<"lost_unit">>}),
    ?assertEqual(12, maps:get(exit_code, Report)),
    ?assertEqual(<<"invariant">>, maps:get(<<"kind">>, maps:get(outcome, Report))).

missing_binary_returns_protocol_error_test() ->
    T = spock:new(#{free => 2, held => 0}),
    ?assertMatch(
        {error, {protocol_error, _}},
        spock:check(T, spec_path(), #{model => <<"conserved">>, spock_bin => "/nonexistent/spock"})
    ).

init_and_gen_event_bridge_test() ->
    {ok, Mgr} = gen_event:start_link(),
    try
        Report = ?SPOCK(
            spec_path(),
            <<"conserved">>,
            #{init => #{free => 2, held => 0}, gen_event => Mgr},
            fun() ->
                %% RabbitMQ-style #event{} record with non-JSON terms (pid, ref)
                gen_event:sync_notify(
                    Mgr,
                    {event, reserve, [{free, 1}, {held, 1}, {pid, self()}, {ref, make_ref()}], none, 0}
                ),
                gen_event:sync_notify(
                    Mgr,
                    {event, cancel, #{free => 2, held => 0, extra_pid => self()}, none, 0}
                )
            end
        ),
        ?assertEqual(true, spock:matches(Report)),
        ?assertEqual(3, maps:get(matched, Report))
    after
        gen_event:stop(Mgr)
    end.

fields_false_action_only_test() ->
    Report = ?SPOCK(
        spec_path(),
        <<"conserved">>,
        #{init => #{}, fields => false},
        fun() ->
            spock:emit_step(<<"reserve">>, #{}),
            spock:emit_step(<<"cancel">>, #{})
        end
    ),
    ?assertEqual(true, spock:matches(Report)).
