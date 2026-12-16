# frozen_string_literal: true

require "minitest/autorun"
require "timeout"
require_relative "../lib/spock/trace"

class RecorderAtomicityTest < Minitest::Test
  def test_lines_allows_reentry_and_returns_the_original_prefix
    check_snapshot(:lines, [{ "state" => { "label" => "sample" } }])
  end

  def test_ndjson_allows_reentry_and_returns_the_original_prefix
    check_snapshot(:to_ndjson, "{\"state\":{\"label\":\"sample\"}}\n")
  end

  def test_close_during_conversion_preserves_no_target_behavior
    recorder = Spock::Trace.record(init: { n: 0 }, register_emitter: true)
    conversions = 0
    nested = { n: 1 }
    nested.define_singleton_method(:each) do |&block|
      conversions += 1
      recorder.close!
      super(&block)
    end
    events = []
    fault = RuntimeError.new("subscriber failed")
    subscriber = lambda do |name, payload|
      events << [name, payload]
      raise fault
    end
    with_notifications(subscriber) do
      Timeout.timeout(3) do
        error = assert_raises(RuntimeError) { Spock::Trace.emit_observe(data: nested) }
        assert_same fault, error
        assert_equal [["spock.observe", { "data" => { "n" => 1 } }]], events
      end
    end
    assert_equal 1, conversions
    assert_equal [{ "state" => { "n" => 0 } }], recorder.lines
  ensure
    recorder&.close!
  end

  private

  def with_notifications(subscriber, &block)
    installed = !defined?(::ActiveSupport)
    Object.const_set(:ActiveSupport, Module.new) if installed
    if defined?(::ActiveSupport::Notifications)
      ::ActiveSupport::Notifications.stub(:instrument, subscriber, &block)
    else
      bus = Module.new
      bus.define_singleton_method(:instrument, &subscriber)
      ::ActiveSupport.const_set(:Notifications, bus)
      yield
    end
  ensure
    ::ActiveSupport.send(:remove_const, :Notifications) if bus
    Object.send(:remove_const, :ActiveSupport) if installed
  end

  def check_snapshot(method, expected)
    recorder = Spock::Trace.record(register_emitter: true)
    entered = Queue.new
    appending = Queue.new
    first = true
    status = nil
    label = Class.new(String) do
      define_method(:to_json) do |*args|
        if first
          first = false
          entered << true
          Timeout.timeout(3) { appending.pop }
          begin
            status = Timeout.timeout(1) { recorder.closed? }
          rescue Timeout::Error
            status = :blocked
          end
        end
        to_s.to_json(*args)
      end
    end
    recorder.init(label: label.new("sample"))
    reader = Thread.new { recorder.public_send(method) }
    Timeout.timeout(2) { entered.pop }
    writer = Thread.new do
      sender = Thread.current
      point = TracePoint.new(:call) do |event|
        next unless Thread.current.equal?(sender) && event.self.equal?(recorder.trace)
        appending << true if event.method_id == :append_sanitized
      end
      point.enable { Spock::Trace.emit_observe(n: 1) }
    end

    assert reader.join(3), "snapshot blocked"
    assert writer.join(3), "writer blocked"
    assert_equal false, status, "serialization blocked reentry"
    assert_equal expected, reader.value
    assert_equal [{ "state" => { "label" => "sample" } }, { "state" => { "n" => 1 } }], recorder.close!.lines
  ensure
    appending << true if appending
    reader&.join(3)
    writer&.join(3)
    recorder&.close! unless reader&.alive? || writer&.alive?
  end
end
