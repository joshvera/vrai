# frozen_string_literal: true

require "fileutils"
require "json"
require "open3"

module Spock
  module Trace
    # Drive a system from its spec through an adapter, with nothing logged inside it (F0022).
    #
    # The recorder checks a run the system logged. +Spock::Trace.drive+ makes the run instead:
    # the model picks each input, an adapter gives it to the system through its own API, and
    # the adapter reads the state back through getters. The oracle is +Spock::Trace.check+'s:
    # some behavior of the model matches every observation.
    #
    # - +apply(action, args)+ calls the system for one input and returns +Drive::TOOK+,
    #   +Drive::Refused.new(why)+ (the system's own guard; nothing changed) or
    #   +Drive::Unsupported.new(why)+ (this adapter can't give that input).
    # - +observe+ reads the state, in the shape of the model's +State+.
    # - +saw+, if defined, returns states the adapter saw during the last +apply+. States the
    #   system reports with +Spock::Trace.emit_observe+/+emit_step+ during +apply+ are collected
    #   too. Some behavior must go through each, in order, and end at the state after the call.
    #
    # One run per seed, each on a fresh system from the block. A failure raises
    # +Drive::Failure+, a +ConformanceError+, with the seed (+SPOCK_DRIVE_SEED=<seed>+ replays
    # it alone), the inputs given, and the run as JSON lines. +SPOCK_DRIVE_DUMP=<dir>+ writes
    # each run's lines to +<dir>/<seed>.jsonl+.
    #
    # +spock trace drive+ runs the loop: it picks the inputs, checks each step and keeps the
    # coverage. This module only runs the system for it, over the protocol documented in
    # +crates/spock/src/trace/drive.rs+ (version +PROTOCOL+).
    module Drive
      SEED_ENV = "SPOCK_DRIVE_SEED"
      DUMP_ENV = "SPOCK_DRIVE_DUMP"
      # The version of +spock trace drive+'s protocol this module speaks.
      PROTOCOL = 1

      TOOK = :took
      # The system refused the input and changed nothing, as a guard of its own.
      Refused = Struct.new(:why)
      # The adapter can't give this input; the run goes on without it.
      Unsupported = Struct.new(:why)

      # What the runs did: +seeds_run+ and +coverage+ as the turmoil runner reports them.
      DriveReport = Struct.new(:seeds_run, :coverage, :steps, :refused, :unsupported, :taken,
                               keyword_init: true)

      # A failed run. +failure+ is "spec", "runtime" (the adapter raised), "conformance",
      # "refused_enabled" or "coverage"; for "conformance", +report+ is +Spock::Trace.check+'s
      # report on +trace+.
      class Failure < ConformanceError
        attr_reader :seed, :step, :failure, :inputs, :trace

        def initialize(done, report = nil)
          @seed, @step, @failure = done["seed"].to_i, done["step"].to_i, done["failure"]
          @inputs, @trace = Array(done["inputs"]), done["trace"].to_s
          shown = @inputs.map { |i| "#{i['action']}#{JSON.generate(i['args'])}" }.join(", ")
          super(report, "seed #{@seed} (replay with #{SEED_ENV}=#{@seed}) failed at step #{@step}: " \
                        "#{@failure}\ninputs: #{shown}\n#{done['message']}")
        end
      end

      FLAGS = {
        require_all_actions: "--require-all-actions",
        require_actions: "--require-actions",
        require_all_fields: "--require-all-fields",
        require_fields: "--require-fields",
        max_stutters: "--max-stutters"
      }.freeze

      module_function

      # Run one fresh system per seed (from the block), as +spock trace drive+ asks, and check
      # each run. +coverage+ takes +CoverageTracker#check+'s gates, over all runs; stutters
      # count the model's, not refusals.
      def drive(spec, model: nil, seeds: 0...20, steps: 20, disabled_every: nil, coverage: nil,
                spock_bin: nil, &start)
        raise ArgumentError, "spock-trace: drive takes a block that starts a system" unless start

        binary = Runner.find_binary(spock_bin: spock_bin)
        last = seeds.exclude_end? ? seeds.end : seeds.end + 1
        args = [binary, "trace", "drive", spec.to_s, "--seeds", "#{seeds.begin}..#{last}", "--steps", steps.to_s]
        args += ["--model", model] if model
        args += ["--disabled-every", disabled_every.to_s] if disabled_every
        (coverage || {}).each do |gate, value|
          flag = FLAGS.fetch(gate)
          next if value.nil? || value == false || value == []

          args << flag
          args << Array(value).join(",") unless value == true
        end
        stdin, stdout, wait = Open3.popen2(*args)
        begin
          done = Serve.new(stdin, stdout, start).run
          report_from(done, spec, model, binary)
        ensure
          stdin.close unless stdin.closed?
          wait.value
        end
      end

      def report_from(done, spec, model, binary)
        unless done.key?("failure")
          return DriveReport.new(seeds_run: done["seeds_run"], coverage: done["coverage"], steps: done["steps"],
                                 refused: done["refused"], unsupported: done["unsupported"], taken: done["taken"])
        end

        report = (Runner.check(done["trace"], spec, model: model, spock_bin: binary) if done["failure"] == "conformance" && !done["trace"].to_s.empty?)
        raise Failure.new(done, report)
      end

      # Answers +spock trace drive+'s requests until it is done.
      class Serve
        def initialize(stdin, stdout, start)
          @stdin, @stdout, @start = stdin, stdout, start
          @system, @seed, @lines = nil, 0, []
        end

        def run
          @stdout.each_line do |raw|
            request = JSON.parse(raw)
            if request.key?("protocol")
              unless request["protocol"] == PROTOCOL
                raise ProtocolError, "spock trace drive speaks protocol #{request['protocol'].inspect}; this spock-trace speaks #{PROTOCOL}"
              end
            elsif request.key?("start")
              dump
              @seed, @lines = request.dig("start", "seed"), []
              reply = guarded { started }
              @lines << { "state" => reply["state"] } if reply.key?("state")
              answer(reply)
            elsif request.key?("apply")
              action, args = request["apply"].values_at("action", "args")
              reply = guarded { apply(action, args) }
              case reply["applied"]
              when "took" then @lines << { "action" => action, "args" => args, "state" => reply["state"] }
              when "refused" then @lines << { "stutter" => true, "state" => reply["state"] }
              end
              answer(reply)
            elsif request.key?("done")
              dump
              return request["done"]
            end
          end
          raise ProtocolError, "spock trace drive exited before it was done"
        end

        private

        def started
          @system = @start.call
          { "state" => Sanitizer.sanitize_state(@system.observe) }
        end

        def answer(message)
          @stdin.puts(JSON.generate(message))
          @stdin.flush
        end

        def guarded
          yield
        rescue StandardError => e
          { "error" => "#{e.class}: #{e.message}" }
        end

        def apply(action, args)
          raise "spock trace drive asked to apply before start" if @system.nil?

          hooks = Recorder.new(scope: :thread, register_emitter: true)
          applied = begin
            @system.apply(action, args)
          ensure
            hooks.close!
          end
          saw = hooks.lines.map { |l| l["state"] }
          saw += @system.saw.map { |s| Sanitizer.sanitize_state(s) } if @system.respond_to?(:saw)
          case applied
          when TOOK then { "applied" => "took", "state" => observe, "saw" => saw }
          when Refused
            { "applied" => "refused", "why" => applied.why.to_s, "state" => observe(refused: true), "saw" => saw }
          when Unsupported then { "applied" => "unsupported", "why" => applied.why.to_s, "saw" => saw }
          else raise TypeError, "apply returned #{applied.inspect}, not TOOK, Refused or Unsupported"
          end
        end

        def observe(refused: false)
          state = @system.observe
          # A scalar would sanitize to {} and become a valid-looking refusal stutter.
          if refused
            case state
            when TrueClass, FalseClass, Integer, Float, String
              raise TypeError, "observe must return a state object after refusal"
            end
          end
          Sanitizer.sanitize_state(state)
        end

        def dump
          folder = ENV.fetch(DUMP_ENV, nil)
          return if folder.nil? || folder.empty? || @lines.empty?

          FileUtils.mkdir_p(folder)
          File.write(File.join(folder, "#{@seed}.jsonl"), @lines.map { |l| "#{JSON.generate(l)}\n" }.join)
        end
      end
    end
  end
end
