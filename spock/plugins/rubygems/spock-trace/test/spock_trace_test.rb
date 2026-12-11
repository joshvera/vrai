# frozen_string_literal: true

require "minitest/autorun"
require "ostruct"
require_relative "../lib/spock/trace"

class SpockTraceTest < Minitest::Test
  SPEC = File.expand_path("../../../../examples/stock_ledger.spock", __dir__)

  Snapshot = Struct.new(:free, :held, keyword_init: true)

  # Minimal ActiveSupport::Notifications-compatible in-memory bus for unit tests
  # (zero external gem dependency).
  class FakeNotificationsBus
    attr_reader :subscribers

    def initialize
      @subscribers = []
    end

    def subscribe(pattern, &block)
      sub = { pattern: pattern, block: block }
      @subscribers << sub
      sub
    end

    def unsubscribe(sub)
      @subscribers.delete(sub)
    end

    def instrument(name, payload = {})
      started = Time.now
      result = block_given? ? yield(payload) : nil
      finished = Time.now
      @subscribers.dup.each do |sub|
        matched = sub[:pattern].is_a?(Regexp) ? (name =~ sub[:pattern]) : (name == sub[:pattern])
        sub[:block].call(name, started, finished, "tx-1", payload) if matched
      end
      result
    end
  end

  def test_trace_builder_snapshot_immutability_and_types
    state = { free: 2, held: 0 }
    trace = Spock::Trace.new(state)
    state[:free] = 999

    assert_equal 2, trace.lines[0]["state"]["free"]
    assert_equal 0, trace.lines[0]["state"]["held"]

    trace.step(:reserve, Snapshot.new(free: 1, held: 1))
    trace.step("cancel", free: 2, held: 0, args: [])

    assert_equal 3, trace.size
    assert_equal "reserve", trace.lines[1]["action"]
    assert_equal 1, trace.lines[1]["state"]["held"]
    assert_equal [], trace.lines[2]["args"]

    report = Spock::Trace.assert_conforms(trace, SPEC, model: "conserved")
    assert report.matches?
    assert_equal 3, report.matched
  end

  def test_trace_builder_strict_validation_errors
    assert_raises(TypeError) { Spock::Trace.new("not a hash") }
    assert_raises(RangeError) { Spock::Trace.new({ free: Float::NAN }) }
    assert_raises(RangeError) { Spock::Trace.new({ free: Float::INFINITY }) }

    cyclic = {}
    cyclic["self"] = cyclic
    assert_raises(ArgumentError) { Spock::Trace.new(cyclic) }

    trace = Spock::Trace.new(free: 2, held: 0)
    assert_raises(ArgumentError) { trace.init(free: 2, held: 0) }
    assert_raises(ArgumentError) { trace.step("", free: 1, held: 1) }
  end

  def test_sanitizer_drops_non_json_values_and_normalizes_types
    cyclic = { a: 1 }
    cyclic[:loop] = cyclic

    clean = Spock::Trace::Sanitizer.sanitize_state(
      free: 2,
      held: 0,
      role: :primary,
      at: Time.utc(2026, 12, 11, 10, 0, 0),
      tags: Set.new([:a, :b]),
      bad_nan: Float::NAN,
      bad_inf: Float::INFINITY,
      bad_proc: proc { 1 },
      bad_thread: Thread.current,
      bad_err: RuntimeError.new("boom"),
      bad_cycle: cyclic
    )

    assert_equal 2, clean["free"]
    assert_equal "primary", clean["role"]
    assert_equal "2026-12-11T10:00:00.000000Z", clean["at"]
    assert_equal %w[a b], clean["tags"].sort
    refute clean.key?("bad_nan")
    refute clean.key?("bad_inf")
    refute clean.key?("bad_proc")
    refute clean.key?("bad_thread")
    refute clean.key?("bad_err")
    assert_equal({ "a" => 1 }, clean["bad_cycle"])
  end

  def test_expect_with_stdlib_logger_and_strict_defaults
    report = Spock::Trace.expect(SPEC, model: "conserved") do |rec|
      log = rec.logger
      assert_kind_of ::Logger, log

      log.info("init", free: 2, held: 0)
      log.info("reserve") { { free: 1, held: 1, ignored_proc: proc {} } }
      log.info(action: "cancel", free: 2, held: 0)
    end

    assert report.matches?
    assert_equal 3, report.matched
  end

  def test_logger_with_prose_mapper_and_with_level
    mapper = lambda do |msg|
      case msg
      when "reserved" then [:step, "reserve", { free: 1, held: 1 }]
      when "canceled" then [:step, "cancel", { free: 2, held: 0 }]
      end
    end

    report = Spock::Trace.expect(
      SPEC,
      model: "conserved",
      init: { free: 2, held: 0 },
      logger_mapper: mapper
    ) do |rec|
      rec.logger.info { "reserved" }
      rec.logger.with_level(:error) do
        rec.logger.info { "this should be filtered out by level" }
      end
      rec.logger.info("canceled")
    end

    assert report.matches?
    assert_equal 3, report.matched
  end

  def test_notifications_bridge_auto_maps_and_detaches_cleanly
    bus = FakeNotificationsBus.new

    report = Spock::Trace.expect(
      SPEC,
      model: "conserved",
      notifications: /\.ledger\z/,
      notifications_bus: bus
    ) do
      assert_equal 1, bus.subscribers.size
      bus.instrument("init.ledger", free: 2, held: 0, obj: Object.new)
      bus.instrument("reserve.ledger", free: 1, held: 1, cb: proc {})
      bus.instrument("cancel.ledger", free: 2, held: 0)
    end

    assert report.matches?
    assert_equal 0, bus.subscribers.size
  end

  def test_emit_helpers_and_thread_scoping
    # No-op when no collector is active
    assert_nil Spock::Trace.emit_init(free: 2, held: 0)

    report = Spock::Trace.expect(SPEC, model: "conserved", scope: :thread) do
      Spock::Trace.emit_init(free: 2, held: 0)
      t = Thread.new { Spock::Trace.emit_step("cancel", free: 99, held: 99) }
      t.join
      Spock::Trace.emit_step("reserve", free: 1, held: 1)
      Spock::Trace.emit_step("cancel", free: 2, held: 0)
    end

    assert report.matches?
    assert_equal 3, report.matched
  end

  def test_expect_preserves_original_error_and_cleans_up_hooks
    bus = FakeNotificationsBus.new

    err = assert_raises(RuntimeError) do
      Spock::Trace.expect(
        SPEC,
        model: "conserved",
        notifications: /\.ledger\z/,
        notifications_bus: bus
      ) do
        assert_equal 1, bus.subscribers.size
        raise "boom inside block"
      end
    end

    assert_equal "boom inside block", err.message
    assert_equal 0, bus.subscribers.size
  end

  def test_action_only_fields_false_mode_and_partial_opt_out
    report = Spock::Trace.expect(SPEC, model: "conserved", fields: false) do |rec|
      rec.init
      rec.step("reserve")
      rec.step("cancel")
    end
    assert report.matches?

    partial_report = Spock::Trace.expect(SPEC, model: "conserved", partial: true) do |rec|
      rec.init(free: 2, held: 0)
      rec.step("reserve", free: 1, held: 1)
    end
    assert partial_report.matches?
  end

  def test_rich_failure_diagnostics_format
    # 1. Divergence diagnostic (why: + trace:)
    div_trace = Spock::Trace.new(free: 2, held: 0)
    div_trace.step("reserve", free: 1, held: 1)
    div_trace.step("cancel", free: 1, held: 0)

    div = Spock::Trace.check(div_trace, SPEC, model: "conserved")
    assert_equal 14, div.exit_code
    assert_equal "diverges", div.kind
    assert_includes div.summary, "why:"
    assert_includes div.summary, "free: spec expects 2, observed 1"
    assert_includes div.summary, "trace:"
    assert_includes div.summary, "3  x diverges here"

    # 2. Invariant violation diagnostic (lost_unit)
    inv = Spock::Trace.check(div_trace, SPEC, model: "lost_unit")
    assert_equal 12, inv.exit_code
    assert_equal "invariant", inv.kind
    assert_includes inv.summary, "violates invariant State::conservation"
    assert_includes inv.summary, "<-- invariant violated"

    # 3. Strict coverage gate failure diagnostic (coverage errors: + hint:)
    cov_trace = Spock::Trace.new(free: 2, held: 0)
    cov_trace.step("reserve", free: 1, held: 1)

    cov_err = assert_raises(Spock::Trace::ConformanceError) do
      Spock::Trace.assert_conforms(cov_trace, SPEC, model: "conserved")
    end
    assert_equal 16, cov_err.report.exit_code
    assert_equal "coverage", cov_err.report.kind
    assert_includes cov_err.message, "coverage errors:"
    assert_includes cov_err.message, "State::cancel"
    assert_includes cov_err.message, "hint: pass `partial: true` or `fields: false`"
  end

  def test_coverage_tracker_and_protocol_errors
    tracker = Spock::Trace::CoverageTracker.new

    t1 = Spock::Trace.new(free: 2, held: 0).step("reserve", free: 1, held: 1)
    Spock::Trace.assert_conforms(t1, SPEC, model: "conserved", partial: true, coverage: tracker)

    res1 = tracker.check(require_all_actions: true)
    refute res1.ok?
    assert_includes res1.missing_actions, "State::cancel"

    t2 = Spock::Trace.new(free: 2, held: 0)
                     .step("reserve", free: 1, held: 1)
                     .step("cancel", free: 2, held: 0)
    Spock::Trace.assert_conforms(t2, SPEC, model: "conserved", coverage: tracker)

    assert tracker.assert_coverage!(require_all_actions: true, require_all_fields: true, max_stutters: 0).ok?

    assert_raises(Spock::Trace::ProtocolError) do
      Spock::Trace.check("", SPEC, model: "conserved")
    end
    assert_raises(Spock::Trace::ProtocolError) do
      Spock::Trace.check(t2, SPEC, model: "conserved", spock_bin: "/nonexistent/spock-binary")
    end
  end

  def test_thread_safety_of_recorder
    rec = Spock::Trace.record(init: { free: 2, held: 0 })
    threads = 10.times.map do
      Thread.new do
        5.times { rec.step("reserve", free: 1, held: 1) }
      end
    end
    threads.each(&:join)
    assert_equal 51, rec.size
  end
end
