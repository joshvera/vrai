-module(gleeunit_spock_ffi).
-export([
    start_collector/0,
    finish_collector/1,
    emit_init/1,
    emit_step/3,
    emit_observe/1,
    run/5
]).

%% Delegate BEAM collection & `:telemetry` integration directly to the shared
%% pure-Erlang `spock` Hex package!
start_collector() ->
    spock:start_collector().

finish_collector(Handle) ->
    case spock:finish_collector(Handle) of
        aborted -> <<>>;
        Bin when is_binary(Bin) -> Bin
    end.

emit_init(StateJson) ->
    spock:emit_init(json:decode(StateJson)),
    nil.

emit_step(Action, ArgsJson, StateJson) ->
    spock:emit_step(Action, json:decode(ArgsJson), json:decode(StateJson)),
    nil.

emit_observe(StateJson) ->
    spock:emit_observe(json:decode(StateJson)),
    nil.

run(SpockBin, Args, Ndjson, TimeoutMs, ExpectedModel) ->
    %% Reuse shared `spock_runner` via `spock:check/3`.
    Opts0 = parse_cli_opts(Args, #{timeout => TimeoutMs}),
    Opts1 =
        case SpockBin of
            <<>> -> Opts0;
            Bin -> Opts0#{spock_bin => Bin}
        end,
    Opts =
        case ExpectedModel of
            <<>> -> Opts1;
            M -> Opts1#{model => M}
        end,
    Spec = extract_spec(Args),
    case spock:check(Ndjson, Spec, Opts) of
        {ok, #{
            spec := OutSpec,
            model := ModelRaw,
            outcome := Outcome,
            states := States,
            matched := Matched,
            exit_code := ExitCode
        } = Report} ->
            ModelOpt =
                case ModelRaw of
                    M2 when is_binary(M2) -> {some, M2};
                    _ -> none
                end,
            Kind = maps:get(<<"kind">>, Outcome, <<>>),
            SummaryText = spock:summary(Report),
            {ok, {report, OutSpec, ModelOpt, map_outcome(Kind, Outcome), States, Matched, ExitCode, SummaryText}};
        {error, {protocol_error, Reason}} ->
            Msg =
                case is_binary(Reason) of
                    true -> Reason;
                    false -> iolist_to_binary(io_lib:format("~p", [Reason]))
                end,
            {error, {protocol_error, Msg}}
    end.

extract_spec([<<"trace">>, Spec | _]) -> Spec;
extract_spec(_) -> <<>>.

parse_cli_opts([], Acc) -> Acc;
parse_cli_opts([<<"--model">>, M | Rest], Acc) -> parse_cli_opts(Rest, Acc#{model => M});
parse_cli_opts([<<"--root">>, R | Rest], Acc) -> parse_cli_opts(Rest, Acc#{root => R});
parse_cli_opts([<<"--max-states">>, N | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{max_states => binary_to_integer(N)});
parse_cli_opts([<<"--require-all-actions">> | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{require_all_actions => true});
parse_cli_opts([<<"--require-actions">>, Csv | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{require_actions => binary:split(Csv, <<",">>, [global])});
parse_cli_opts([<<"--require-all-fields">> | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{require_all_fields => true});
parse_cli_opts([<<"--require-fields">>, Csv | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{require_fields => binary:split(Csv, <<",">>, [global])});
parse_cli_opts([<<"--max-stutters">>, N | Rest], Acc) ->
    parse_cli_opts(Rest, Acc#{max_stutters => binary_to_integer(N)});
parse_cli_opts([_ | Rest], Acc) -> parse_cli_opts(Rest, Acc).

map_outcome(<<"matches">>, _) -> matches;
map_outcome(<<"diverges">>, O) -> {diverges, maps:get(<<"line">>, O, 0)};
map_outcome(<<"invariant">>, O) -> {invariant, maps:get(<<"name">>, O, <<>>), maps:get(<<"line">>, O, 0)};
map_outcome(<<"step_property">>, O) -> {step_property, maps:get(<<"name">>, O, <<>>), maps:get(<<"line">>, O, 0)};
map_outcome(<<"coverage">>, O) -> {coverage, maps:get(<<"errors">>, O, [])};
map_outcome(<<"error">>, O) -> {checker_error, maps:get(<<"message">>, O, <<>>)}.
