# frozen_string_literal: true

# Spock::Trace.drive: the write-behind cache in drive_cache.rb against the models of
# crates/spock_trace/tests/drive/cache.spock (F0022). Needs SPOCK_BIN or `spock` on the PATH.

require "minitest/autorun"
require_relative "../lib/spock/trace"
require_relative "drive_cache"

class DriveTest < Minitest::Test
  SPEC = File.expand_path("../../../../crates/spock_trace/tests/drive/cache.spock", __dir__)
  KEYS = %w[a b c].freeze
  Drive = Spock::Trace::Drive

  # One method per input the model gives, and an observation: no log in the cache.
  class CacheAdapter
    def initialize(cache) = @cache = cache

    def apply(action, args)
      case action
      when "State::put" then @cache.put(*args)
      when "State::flush" then @cache.flush
      end
      Drive::TOOK
    end

    def observe
      read = ->(h) { KEYS.to_h { |k| [k, h[k]] } }
      { "durable" => read.call(@cache.disk), "pending" => read.call(@cache.held) }
    end
  end

  # Reports each write-back it makes during a call with Spock::Trace.emit_observe, as a
  # listener in the system would.
  class Reporting < CacheAdapter
    def initialize(cache)
      super
      adapter = self
      cache.define_singleton_method(:write_back_oldest) do
        super()
        Spock::Trace.emit_observe(adapter.observe)
      end
    end
  end

  # Gives no flush.
  class PutsOnly < CacheAdapter
    def apply(action, args)
      action == "State::flush" ? Drive::Unsupported.new("no flush") : super
    end
  end

  # Its listeners see a put publish every held-back write to disk, which the put then takes
  # back: each state is the model's (a flush, then the put from before it), but the second
  # doesn't follow from the first, as durable writes stay durable.
  class Retracts < CacheAdapter
    def apply(action, args)
      if action == "State::put"
        now = observe
        durable = KEYS.to_h { |k| [k, now["pending"][k] || now["durable"][k]] }
        Spock::Trace.emit_observe({ "durable" => durable, "pending" => KEYS.to_h { |k| [k, nil] } })
      end
      super
    end
  end

  def background(fault = nil, seeds: 0...100, adapter: CacheAdapter)
    Spock::Trace.drive(SPEC, model: "background", seeds: seeds) { adapter.new(Cache.new(2, fault)) }
  end

  def hook(fault = nil, seeds: 0...100, adapter: CacheAdapter, **opts)
    Spock::Trace.drive(SPEC, model: "hook", seeds: seeds, **opts) { adapter.new(Cache.new(nil, fault)) }
  end

  def test_write_backs_on_its_own_match_hidden_steps
    report = background
    assert_equal 100, report.seeds_run
    assert_equal 2000, report.taken["State::put"]
  end

  def test_a_write_back_that_loses_the_value_diverges
    failed = assert_raises(Drive::Failure) { background(:write_back_loses) }
    assert_equal "conformance", failed.failure
  end

  def test_write_backs_on_flush_match_the_hook
    assert_operator hook.taken["State::flush"], :>, 0
  end

  def test_a_flush_that_skips_a_key_diverges
    failed = assert_raises(Drive::Failure) { hook(:flush_skips_last) }
    assert_equal "conformance", failed.failure
    assert_equal "State::flush", failed.inputs.last["action"]
  end

  def test_a_failure_is_a_conformance_error_with_the_report
    failed = assert_raises(Spock::Trace::ConformanceError) { hook(:flush_skips_last) }
    assert_equal "diverges", failed.report.kind
    assert_equal failed.report.states, failed.trace.count("\n")
  end

  def test_coverage_gates_cover_every_action_and_field
    hook(seeds: 0...20, coverage: { require_all_actions: true, require_all_fields: true, max_stutters: 0 })
  end

  def test_a_missing_action_fails_the_coverage_gate
    failed = assert_raises(Drive::Failure) do
      hook(seeds: 0...5, adapter: PutsOnly, coverage: { require_all_actions: true })
    end
    assert_equal "coverage", failed.failure
    assert_includes failed.message, "State::flush"
  end

  def test_a_hidden_step_seen_during_a_call_conforms
    background(seeds: 0...50, adapter: Reporting)
  end

  def test_a_state_seen_during_a_call_that_no_behavior_passes_through_fails
    failed = assert_raises(Drive::Failure) { hook(seeds: 0...20, adapter: Reporting) }
    assert_equal "conformance", failed.failure
    assert_includes failed.message, "seen during State::flush"
  end

  def test_a_state_after_the_call_that_does_not_follow_from_those_seen_during_it_fails
    failed = assert_raises(Drive::Failure) { hook(adapter: Retracts) }
    assert_equal "conformance", failed.failure
    assert_includes failed.message, "doesn't follow from those seen during"
  end
end
