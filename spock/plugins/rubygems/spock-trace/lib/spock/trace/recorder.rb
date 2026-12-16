# frozen_string_literal: true

require_relative "logger"
require_relative "notifications"
require_relative "sanitizer"
require_relative "trace"

module Spock
  module Trace
    # Thread-safe recorder bridging explicit state hooks, stdlib ::Logger,
    # ActiveSupport::Notifications, and Spock::Trace.emit_* into a TraceBuilder.
    class Recorder
      Emission = Struct.new(:kind, :action, :state, :args)
      private_constant :Emission

      attr_reader :trace

      def initialize(
        init: nil,
        fields: true,
        logger_level: ::Logger::DEBUG,
        logger_mapper: nil,
        mapper: nil,
        notifications: nil,
        notifications_bus: nil,
        scope: :all,
        register_emitter: false
      )
        @trace = TraceBuilder.new
        @actions_only = (fields == false)
        @logger_level = logger_level
        @logger_mapper = logger_mapper || mapper
        @notifications_mapper = mapper
        @owner_thread = scope == :thread ? Thread.current : nil
        @mutex = Mutex.new
        @closed = false
        @pending = []
        @logger = nil
        @bridges = []
        @emitter_registered = false

        unless init.nil?
          init(init)
        end

        if notifications
          attach_notifications!(notifications, bus: notifications_bus, mapper: @notifications_mapper)
        end

        if register_emitter
          Spock::Trace.__register_collector__(self, owner_thread: @owner_thread)
          @emitter_registered = true
        end
      end

      def init(state = nil, **state_kwargs)
        return self if closed?

        state = state_kwargs if state.nil? && !state_kwargs.empty?
        append(:init, state)
        self
      end

      def step(action, state = nil, args: nil, **state_kwargs)
        return self if closed?

        if state.nil? && !state_kwargs.empty?
          state = state_kwargs
        elsif state.is_a?(Hash) && !state_kwargs.empty?
          state = state.merge(state_kwargs)
        end
        append(:step, state, action, args)
        self
      end

      def observe(state = nil, **state_kwargs)
        return self if closed?

        state = state_kwargs if state.nil? && !state_kwargs.empty?
        append(:observe, state)
        self
      end

      # Dispatches the return value of a logger_mapper or notifications mapper:
      # - nil / false / :ignore -> ignored
      # - [:init, state] -> init(state)
      # - [:observe, state] -> observe(state)
      # - [:step, action, state] -> step(action, state)
      # - [:step, action, args, state] -> step(action, state, args: args)
      # - { kind: :step, action: ..., state: ..., args: ... } -> dispatched
      def record_mapped(mapped)
        return self if mapped.nil? || mapped == false || mapped == :ignore || closed?

        if mapped.is_a?(Array)
          kind = mapped[0]
          case kind
          when :init, "init"
            init(mapped[1] || {})
          when :observe, "observe"
            observe(mapped[1] || {})
          when :step, "step"
            if mapped.length >= 4 && mapped[2].is_a?(Array)
              step(mapped[1], mapped[3], args: mapped[2])
            else
              step(mapped[1], mapped[2])
            end
          end
        elsif mapped.is_a?(Hash)
          kind = mapped[:kind] || mapped["kind"]
          state = mapped.key?(:state) ? mapped[:state] : mapped["state"]
          action = mapped[:action] || mapped["action"]
          args = mapped.key?(:args) ? mapped[:args] : mapped["args"]
          case kind
          when :init, "init"
            init(state || {})
          when :observe, "observe"
            observe(state || {})
          when :step, "step"
            step(action, state, args: args)
          end
        end

        self
      end

      # Returns a stdlib ::Logger subclass backed by this Recorder.
      # 100% safe for parallel tests when injected into the system under test.
      def logger
        @mutex.synchronize do
          @logger ||= Logger.new(self, level: @logger_level, mapper: @logger_mapper)
        end
      end

      # Attaches an ActiveSupport::Notifications (or compatible bus) bridge
      # that is automatically detached when close! is called.
      def attach_notifications!(pattern = true, bus: nil, mapper: @notifications_mapper)
        bridge = NotificationsBridge.new(
          self,
          pattern: pattern,
          bus: bus,
          mapper: mapper,
          owner_thread: @owner_thread
        )
        @mutex.synchronize { @bridges << bridge }
        bridge
      end

      def close!
        bridges = nil
        was_emitter = false
        @mutex.synchronize do
          return self if @closed

          # Complete every selected emission even if its dispatcher is paused.
          flush_pending
          @closed = true
          bridges = @bridges.dup
          @bridges.clear
          was_emitter = @emitter_registered
          @emitter_registered = false
        end

        Spock::Trace.__unregister_collector__(self) if was_emitter
        bridges.each(&:detach!)
        self
      end

      def closed?
        @mutex.synchronize { @closed }
      end

      def length
        @trace.length
      end
      alias size length

      def empty?
        @trace.empty?
      end

      def lines
        @trace.lines
      end

      def to_ndjson
        @trace.to_ndjson
      end

      private

      # Conversion can execute user code. Finish it before admission and
      # outside both locks. Only plain action strings reach the builder.
      def prepare_emission(kind, state, action, args)
        # Distinguish skipped conversion from a genuine empty state when
        # close wins admission and dispatch falls back to notifications.
        payload = Sanitizer.sanitize_state(state) unless @actions_only
        clean_args = args.nil? ? nil : Sanitizer.sanitize_args(args)
        if kind == :step
          action = action.to_s if Symbol === action
          action = String.new(action) if String === action
          unless String === action && !action.empty?
            raise ArgumentError, "spock-trace: action must be a non-empty String or Symbol"
          end
        end
        Emission.new(kind, action, payload, clean_args)
      end

      # Selection commits the event to this recorder. Both the dispatcher
      # and close! can drain it, but only one can consume it.
      def admit_emission(event)
        @mutex.synchronize do
          return false if @closed

          @pending << event
          true
        end
      end

      def append(kind, state, action = nil, args = nil)
        # Dispatch has already queued its snapshot. Direct recorder calls
        # prepare and admit here, rechecking close after any user conversion.
        unless Emission === state
          event = prepare_emission(kind, state, action, args)
          return unless admit_emission(event)
        end
        @mutex.synchronize { flush_pending }
      end

      def flush_pending
        until @pending.empty?
          event = @pending.first
          @trace.append_sanitized(event.kind, action: event.action, state: event.state || {}, args: event.args)
          @pending.shift
        end
      end
    end
  end
end
