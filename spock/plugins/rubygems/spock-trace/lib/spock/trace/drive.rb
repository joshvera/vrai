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
    #   too. Each must be a state some behavior passes through between the states before and
    #   after the call.
    #
    # One run per seed, each on a fresh system from the block. A failure raises
    # +Drive::Failure+, a +ConformanceError+, with the seed (+SPOCK_DRIVE_SEED=<seed>+ replays
    # it alone), the inputs given, and the run as JSON lines. +SPOCK_DRIVE_DUMP=<dir>+ writes
    # each run's lines to +<dir>/<seed>.jsonl+.
    #
    # The picks match +spock_trace::drive+ in Rust for the same seed. The session it speaks to
    # (+spock trace SPEC --session+) is plumbing for this module, with a version of its own
    # (+PROTOCOL+); tests use +drive+.
    module Drive
      SEED_ENV = "SPOCK_DRIVE_SEED"
      DUMP_ENV = "SPOCK_DRIVE_DUMP"
      # The version of +spock trace --session+ this module speaks.
      PROTOCOL = 1

      TOOK = :took
      # The system refused the input and changed nothing, as a guard of its own.
      Refused = Struct.new(:why)
      # The adapter can't give this input; the run goes on without it.
      Unsupported = Struct.new(:why)

      # What the runs did: +seeds_run+ and +coverage+ as the turmoil runner reports them.
      DriveReport = Struct.new(:seeds_run, :coverage, :steps, :refused, :unsupported, :taken) do
        def initialize = super(0, CoverageTracker.new, 0, 0, 0, Hash.new(0))
      end

      # A failed run. +failure+ is "spec", "runtime" (the adapter raised), "conformance",
      # "refused_enabled" or "coverage"; +report+ is spock's verdict when there is one.
      class Failure < ConformanceError
        attr_reader :seed, :step, :failure, :inputs, :trace

        def initialize(seed:, step:, failure:, inputs:, trace:, report: nil, message: nil)
          @seed, @step, @failure, @inputs, @trace = seed, step, failure, inputs, trace
          shown = inputs.map { |i| "#{i['action']}#{JSON.generate(i['args'])}" }.join(", ")
          detail = message || report&.summary.to_s
          super(report, "seed #{seed} (replay with #{SEED_ENV}=#{seed}) failed at step #{step}: " \
                        "#{failure}\ninputs: #{shown}\n#{detail}")
        end
      end

      # The walk's generator (+spock_engine::walk::Rng+), the same in every language.
      class SplitMix64
        MASK = (1 << 64) - 1

        def initialize(seed)
          @state = seed & MASK
        end

        def next_u64
          @state = (@state + 0x9E3779B97F4A7C15) & MASK
          z = @state
          z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
          z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
          z ^ (z >> 31)
        end

        def below(n)
          zone = MASK - (MASK % n)
          loop do
            x = next_u64
            return x % n if x < zone
          end
        end
      end

      # +spock trace SPEC --model MODEL --session+: one request per line, one answer each.
      class Session
        def initialize(spec, model, spock_bin)
          args = [Runner.find_binary(spock_bin: spock_bin), "trace", spec.to_s, "--session"]
          args += ["--model", model] if model
          @stdin, @stdout, @wait = Open3.popen2(*args)
        end

        def ask(request)
          @stdin.puts(JSON.generate(request))
          @stdin.flush
          answer = @stdout.gets or raise ProtocolError.new("spock trace --session exited", exit_code: @wait.value.exitstatus)
          JSON.parse(answer)
        end

        def close
          @stdin.close
          @wait.value
        end
      end

      module_function

      # A session's report as a +Report+, its outcome in v1's kinds.
      def report_from(doc)
        outcome = doc["outcome"]
        outcome = outcome.merge("kind" => "coverage") if outcome["kind"] == "gate_failed"
        raw_cov = doc["coverage"]
        cov = if raw_cov.is_a?(Hash)
                CoverageSummary.new(
                  actions: Array(raw_cov["actions"]), leaf_actions: Array(raw_cov["leaf_actions"]),
                  missing_actions: Array(raw_cov["missing_actions"]),
                  observed_fields: Array(raw_cov["observed_fields"]),
                  spec_fields: Array(raw_cov["spec_fields"]),
                  missing_fields: Array(raw_cov["missing_fields"]), stutters: raw_cov["stutters"].to_i
                )
              end
        Report.new(
          version: doc["version"], spec: doc["spec"].to_s, model: doc["model"], trace: doc["trace"].to_s,
          outcome: outcome, states: doc["states"].to_i, matched: doc["matched"].to_i, most: doc["most"].to_i,
          generated: doc["generated"].to_i, seconds: doc["seconds"].to_f, behavior: Array(doc["behavior"]),
          coverage: cov, exit_code: EXIT_FOR_KIND.fetch(outcome["kind"], 150)
        )
      end

      # Run one fresh system per seed (from the block) and check each run as it goes.
      # +coverage+ takes +CoverageTracker#check+'s gates, over all runs; stutters count the
      # model's, not refusals.
      def drive(spec, model: nil, seeds: 0...20, steps: 20, disabled_every: nil, coverage: nil,
                spock_bin: nil, &start)
        raise ArgumentError, "spock-trace: drive takes a block that starts a system" unless start

        if (fixed = ENV[SEED_ENV]) && !fixed.empty?
          seeds = fixed.to_i...(fixed.to_i + 1)
        end
        session = Session.new(spec, model, spock_bin)
        begin
          version = session.ask({ "protocol" => true }).dig("outcome", "version")
          unless version == PROTOCOL
            raise ProtocolError, "spock trace --session speaks protocol #{version.inspect}; this spock-trace speaks #{PROTOCOL}"
          end

          listed = session.ask({ "inputs" => true })
          unless listed.dig("outcome", "kind") == "inputs"
            raise Failure.new(seed: seeds.first, step: 0, failure: "spec", inputs: [], trace: "",
                              report: report_from(listed))
          end

          roles = session.ask({ "roles" => true }).dig("outcome", "roles")
          run = Run.new(session, listed["inputs"], roles.values.none? { |r| r["seen"] == "hidden" },
                        steps, disabled_every)
          report = DriveReport.new
          seeds.each do |seed|
            run.one(start.call, seed, report)
            session.ask({ "reset" => true })
            report.seeds_run += 1
          end
          if coverage
            result = report.coverage.check(**coverage)
            unless result.ok?
              raise Failure.new(seed: seeds.first, step: 0, failure: "coverage", inputs: [], trace: "",
                                message: result.message)
            end
          end
          report
        ensure
          session.close
        end
      end

      def dump(seed, lines)
        folder = ENV[DUMP_ENV]
        return if folder.nil? || folder.empty?

        FileUtils.mkdir_p(folder)
        File.write(File.join(folder, "#{seed}.jsonl"), lines.map { |l| "#{JSON.generate(l)}\n" }.join)
      end

      # One run's loop.
      class Run
        def initialize(session, inputs, strict, steps, disabled_every)
          @session, @inputs, @strict, @steps, @disabled_every = session, inputs, strict, steps, disabled_every
          @probes = inputs.map { |i| { "action" => i["action"], "args" => i["args"] } }
        end

        def one(system, seed, report)
          @seed, @system, @lines, @given = seed, system, [], []
          rng = SplitMix64.new(seed)
          refusals = 0
          push(0, { "state" => observe(0) })
          live = Array.new(@inputs.size, true)
          (1..@steps).each do |step|
            answers = @session.ask({ "enableds" => @probes })
            raise failed(step, "conformance", answers) unless answers.dig("outcome", "kind") == "answers"

            holds = answers["answers"].map { |a| a.dig("outcome", "holds") }
            indices = (0...@inputs.size).select { |i| live[i] }
            on = indices.reject { |i| holds[i] == "none" }
            off = indices.select { |i| holds[i] == "none" }
            probe_off = !off.empty? && !@disabled_every.nil? && rng.below(@disabled_every).zero?
            pool = probe_off || on.empty? ? off : on
            break if pool.empty?

            i = pool[rng.below(pool.size)]
            @given << @inputs[i]
            action, args = @inputs[i].values_at("action", "args")
            applied, seen = apply(step, action, args)
            ending = observe(step) unless seen.empty? && applied.is_a?(Unsupported)
            inside(step, seen, ending, action) unless seen.empty?
            case applied
            when TOOK
              push(step, { "action" => action, "args" => args, "state" => ending })
              report.steps += 1
              report.taken[action] += 1
            when Refused
              if @strict && holds[i] == "all"
                raise failed(step, "refused_enabled", nil,
                             "the system refused #{action}#{JSON.generate(args)} (#{applied.why}), " \
                             "which the model enables in every state the run could be in")
              end
              # A refusal changes nothing: the state after is the state before.
              push(step, { "stutter" => true, "state" => ending })
              report.refused += 1
              refusals += 1
            when Unsupported
              live[i] = false
              report.unsupported += 1
            else
              raise TypeError, "apply returned #{applied.inspect}, not TOOK, Refused or Unsupported"
            end
          end
          finish = @session.ask({ "finish" => true })
          Drive.dump(seed, @lines)
          raise failed(@steps, "conformance", finish) unless finish.dig("outcome", "kind") == "matches"

          done = Drive.report_from(finish)
          done.coverage.stutters = [done.coverage.stutters - refusals, 0].max if done.coverage
          report.coverage.record(done)
        end

        private

        def failed(step, failure, doc = nil, message = nil)
          Failure.new(seed: @seed, step: step, failure: failure, inputs: @given.dup,
                      trace: @lines.map { |l| "#{JSON.generate(l)}\n" }.join,
                      report: doc && Drive.report_from(doc), message: message)
        end

        def call(step)
          yield
        rescue StandardError => e
          raise failed(step, "runtime", nil, "#{e.class}: #{e.message}")
        end

        def observe(step)
          Sanitizer.sanitize_state(call(step) { @system.observe })
        end

        # The input's outcome, and the states seen during the call: those the system emitted
        # and those the adapter's +saw+ returns.
        def apply(step, action, args)
          hooks = Recorder.new(scope: :thread, register_emitter: true)
          applied = begin
            call(step) { @system.apply(action, args) }
          ensure
            hooks.close!
          end
          seen = hooks.lines.map { |l| l["state"] }
          seen += call(step) { @system.saw }.map { |s| Sanitizer.sanitize_state(s) } if @system.respond_to?(:saw)
          [applied, seen]
        end

        def push(step, line)
          @lines << line
          answer = @session.ask({ "push" => line })
          raise failed(step, "conformance", answer) unless answer.dig("outcome", "kind") == "took"
        end

        # Check the states seen during a call, in order, and then the state after it, on a
        # branch forgotten afterwards: some behavior goes through each, from the state before
        # the call, and ends where the call left the system. The call's own line then follows
        # the state before it: the model takes the input to the state after.
        def inside(step, seen, ending, action)
          @session.ask({ "mark" => true })
          begin
            (seen + [ending]).each_with_index do |state, k|
              line = { "state" => state }
              answer = @session.ask({ "push" => line })
              next if answer.dig("outcome", "kind") == "took"

              @lines << line
              what = if k < seen.size
                       "a state seen during #{action} is in no behavior of the model"
                     else
                       "the state after #{action} doesn't follow from those seen during it"
                     end
              raise failed(step, "conformance", answer, "#{what}:\n#{Drive.report_from(answer).summary}")
            end
          ensure
            @session.ask({ "rewind" => true })
          end
        end
      end
    end
  end
end
