# frozen_string_literal: true

# Drives the write-behind cache from tests/drive/cache.spock in spock_trace (F0022).
# Run: SPOCK_BIN=... ruby test_cache.rb

require "minitest/autorun"
require_relative "cache"
require_relative "spock_drive"

SPEC = File.expand_path("../../../crates/spock_trace/tests/drive/cache.spock", __dir__)
KEYS = %w[a b c].freeze

# One method per input the model gives, and an observation: no log in the cache.
class CacheAdapter
  def initialize(cache) = @cache = cache

  def apply(action, args)
    case action
    when "State::put" then @cache.put(*args)
    when "State::flush" then @cache.flush
    end
    SpockDrive::TOOK
  end

  def observe
    read = ->(h) { KEYS.to_h { |k| [k, h[k]] } }
    { "durable" => read.call(@cache.disk), "pending" => read.call(@cache.held) }
  end
end

class CacheTest < Minitest::Test
  def background(fault = nil)
    SpockDrive.drive(SPEC, "background", seeds: 0...100, steps: 20) { CacheAdapter.new(Cache.new(2, fault)) }
  end

  def hook(fault = nil)
    SpockDrive.drive(SPEC, "hook", seeds: 0...100, steps: 20) { CacheAdapter.new(Cache.new(nil, fault)) }
  end

  def test_write_backs_on_its_own_match_hidden_steps
    driven = background
    assert_equal 100, driven.seeds_run
    assert_equal 2000, driven.taken["State::put"]
  end

  def test_a_write_back_that_loses_the_value_diverges
    failed = assert_raises(SpockDrive::DriveFailure) { background(:write_back_loses) }
    assert_equal "diverged", failed.why
  end

  def test_write_backs_on_flush_match_the_hook
    assert_operator hook.taken["State::flush"], :>, 0
  end

  def test_a_flush_that_skips_a_key_diverges
    failed = assert_raises(SpockDrive::DriveFailure) { hook(:flush_skips_last) }
    assert_equal "diverged", failed.why
    assert_equal "State::flush", failed.inputs.last["action"]
  end
end
