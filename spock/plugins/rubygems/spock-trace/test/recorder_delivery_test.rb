# frozen_string_literal: true

require "minitest/autorun"
require "timeout"
require_relative "../lib/spock/trace"

class RecorderDeliveryTest < Minitest::Test
  def test_close_after_selection_includes_the_observation_once
    check_close(:observe)
  end

  def test_close_during_append_returns_a_complete_stable_trace
    check_close(:append_sanitized)
  end

  def test_payload_conversion_can_reenter_and_raise_without_leaking_work
    recorder = Spock::Trace.record(register_emitter: true)
    nested = { n: 2 }
    nested.define_singleton_method(:each) do |&block|
      Spock::Trace.emit_observe(n: 1)
      super(&block)
    end
    broken = {}
    broken.define_singleton_method(:each) { raise "bad payload" }

    Timeout.timeout(3) do
      Spock::Trace.emit_observe(data: nested)
      error = assert_raises(RuntimeError) { Spock::Trace.emit_observe(data: broken) }
      assert_equal "bad payload", error.message
      Spock::Trace.emit_observe(n: 3)
      recorder.close!
    end
    expected = [{ "n" => 1 }, { "data" => { "n" => 2 } }, { "n" => 3 }]
    assert_equal expected, recorder.lines.map { |line| line.fetch("state") }
  ensure
    recorder&.close!
  end

  private

  def check_close(method)
    recorder = Spock::Trace.record(init: { n: 0 }, register_emitter: true)
    target = method == :observe ? recorder : recorder.trace
    paused = Queue.new
    resume = Queue.new
    progress = Queue.new

    emitter = Thread.new do
      producer = Thread.current
      pause = TracePoint.new(:call) do |point|
        next unless Thread.current.equal?(producer) && point.self.equal?(target) && point.method_id == method

        paused << true
        Timeout.timeout(3) { resume.pop }
      end
      pause.enable { Spock::Trace.emit_observe(n: 1) }
    end
    Timeout.timeout(2) { paused.pop }

    closer = Thread.new do
      closing = Thread.current
      # Let an in-progress append finish if close needs its lock. Otherwise
      # capture the close result while the emitter is still paused.
      contention = TracePoint.new(:call, :c_call) do |point|
        next unless Thread.current.equal?(closing) && point.method_id == :synchronize
        next unless Mutex === point.self && point.self.locked? && !point.self.owned?

        progress << :contended
      end
      contention.enable { recorder.close! }
      snapshot = recorder.to_ndjson
      progress << :closed
      snapshot
    end

    Timeout.timeout(2) { progress.pop }
    resume << true
    assert closer.join(2), "close did not return"
    assert emitter.join(2), "emitter did not return"
    expected = "{\"state\":{\"n\":0}}\n{\"state\":{\"n\":1}}\n"
    assert_equal expected, closer.value, "incomplete trace at close"
    assert_equal expected, recorder.to_ndjson, "late or duplicate observation"
    assert_nil emitter.value
  ensure
    resume << true if resume
    emitter&.join(2)
    closer&.join(2)
    recorder&.close! unless closer&.alive? || emitter&.alive?
  end
end
