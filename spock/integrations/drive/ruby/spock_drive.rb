# frozen_string_literal: true

# Drive a system from its spock spec, a step at a time, with nothing logged inside it (F0022).
#
# An adapter is the system under test as the spec sees it: +apply(action, args)+ calls the
# system's own API for one input and returns +SpockDrive::TOOK+, +SpockDrive::Refused+ or
# +SpockDrive::Unsupported+, and +observe+ reads its state into the model's +State+ shape (a
# Hash; a field left out is unknown). +SpockDrive.drive+ runs one fresh system per seed. Each
# step it asks the model which inputs are enabled in the states the run could be in, picks one,
# applies it, observes, and pushes the step to +spock trace --session+. The oracle is spock
# trace's: some behavior of the model matches every observation.
#
# The picks match +spock_trace::drive+ in Rust for the same seed.

require "fileutils"
require "json"
require "open3"

module SpockDrive
  SEED_ENV = "SPOCK_DRIVE_SEED"
  DUMP_ENV = "SPOCK_DRIVE_DUMP"

  TOOK = :took
  # The system refused the input and changed nothing, as a guard of its own.
  Refused = Struct.new(:why)
  # The adapter can't give this input; the run goes on without it.
  Unsupported = Struct.new(:why)

  Driven = Struct.new(:seeds_run, :steps, :refused, :unsupported, :taken) do
    def initialize = super(0, 0, 0, 0, Hash.new(0))
  end

  # A failed run: its seed (+SPOCK_DRIVE_SEED+ replays it), the inputs, the trace as JSON lines
  # for +spock trace SPEC -+, and spock's report when it has one.
  class DriveFailure < StandardError
    attr_reader :seed, :step, :why, :inputs, :trace, :report

    def initialize(seed, step, why, inputs, trace, report = nil, detail = nil)
      @seed, @step, @why, @inputs, @trace, @report = seed, step, why, inputs, trace, report
      shown = inputs.map { |i| "#{i["action"]}#{JSON.generate(i["args"])}" }.join(", ")
      super("seed #{seed} (replay with #{SEED_ENV}=#{seed}) failed at step #{step}: #{why}\n" \
            "inputs: #{shown}\n#{detail || JSON.generate(report)}")
    end
  end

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
    def initialize(spec, model, spock = nil)
      args = [spock || ENV.fetch("SPOCK_BIN", "spock"), "trace", spec.to_s]
      args += ["--model", model] if model
      @stdin, @stdout, @wait = Open3.popen2(*args, "--session")
    end

    def ask(request)
      @stdin.puts(JSON.generate(request))
      @stdin.flush
      answer = @stdout.gets or raise "spock --session exited (#{@wait.value})"
      JSON.parse(answer)
    end

    def close
      @stdin.close
      @wait.value
    end
  end

  module_function

  def drive(spec, model, seeds: 0...20, steps: 20, disabled_every: nil, spock: nil, &start)
    if (fixed = ENV[SEED_ENV]) && !fixed.empty?
      seeds = fixed.to_i...(fixed.to_i + 1)
    end
    session = Session.new(spec, model, spock)
    begin
      listed = session.ask({ "inputs" => true })
      raise DriveFailure.new(seeds.first, 0, "spec", [], "", listed) unless listed.dig("outcome", "kind") == "inputs"

      inputs = listed["inputs"]
      roles = session.ask({ "roles" => true }).dig("outcome", "roles")
      strict = roles.values.none? { |r| r["seen"] == "hidden" }
      driven = Driven.new
      seeds.each do |seed|
        run(session, inputs, strict, start.call, seed, steps, disabled_every, driven)
        session.ask({ "reset" => true })
        driven.seeds_run += 1
      end
      driven
    ensure
      session.close
    end
  end

  def run(session, inputs, strict, system, seed, steps, disabled_every, driven)
    rng = SplitMix64.new(seed)
    lines = []
    given = []
    fail_with = lambda do |step, why, report = nil, detail = nil|
      DriveFailure.new(seed, step, why, given, lines.map { |l| JSON.generate(l) }.join("\n"), report, detail)
    end
    push = lambda do |step, line|
      lines << line
      answer = session.ask({ "push" => line })
      raise fail_with.call(step, "diverged", answer) unless answer.dig("outcome", "kind") == "took"
    end

    push.call(0, { "state" => system.observe })
    live = Array.new(inputs.size, true)
    probes = inputs.map { |i| { "action" => i["action"], "args" => i["args"] } }
    (1..steps).each do |step|
      answers = session.ask({ "enableds" => probes })
      raise fail_with.call(step, "diverged", answers) unless answers.dig("outcome", "kind") == "answers"

      holds = answers["answers"].map { |a| a.dig("outcome", "holds") }
      indices = (0...inputs.size).select { |i| live[i] }
      on = indices.reject { |i| holds[i] == "none" }
      off = indices.select { |i| holds[i] == "none" }
      probe_off = !off.empty? && !disabled_every.nil? && rng.below(disabled_every).zero?
      pool = probe_off || on.empty? ? off : on
      break if pool.empty?

      i = pool[rng.below(pool.size)]
      given << inputs[i]
      action, args = inputs[i].values_at("action", "args")
      case (applied = system.apply(action, args))
      when TOOK
        push.call(step, { "action" => action, "args" => args, "state" => system.observe })
        driven.steps += 1
        driven.taken[action] += 1
      when Refused
        if strict && holds[i] == "all"
          raise fail_with.call(step, "refused_enabled", nil,
                               "the system refused #{action}#{JSON.generate(args)} (#{applied.why}), " \
                               "which the model enables in every state the run could be in")
        end
        # A refusal changes nothing: the state after is the state before.
        push.call(step, { "stutter" => true, "state" => system.observe })
        driven.refused += 1
      when Unsupported
        live[i] = false
        driven.unsupported += 1
      else
        raise TypeError, "apply returned #{applied.inspect}, not TOOK, Refused or Unsupported"
      end
    end
    finish = session.ask({ "finish" => true })
    dump(seed, lines)
    raise fail_with.call(steps, "diverged", finish) unless finish.dig("outcome", "kind") == "matches"
  end

  def dump(seed, lines)
    folder = ENV[DUMP_ENV]
    return if folder.nil? || folder.empty?

    FileUtils.mkdir_p(folder)
    File.write(File.join(folder, "#{seed}.jsonl"), lines.map { |l| "#{JSON.generate(l)}\n" }.join)
  end
end
