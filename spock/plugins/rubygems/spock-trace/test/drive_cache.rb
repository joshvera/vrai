# frozen_string_literal: true

# A write-behind cache: it holds at most +capacity+ keys back, and a put of another key when
# full first writes the oldest one to disk, a step of its own that no caller asks for. With no
# capacity it writes back only on +flush+. It logs nothing.
class Cache
  attr_reader :disk, :held

  def initialize(capacity = nil, fault = nil)
    @capacity, @fault = capacity, fault
    @disk = {}
    @held = {} # insertion order: oldest first
  end

  def put(k, v)
    full = !@capacity.nil? && @held.size >= @capacity
    write_back_oldest if full && !@held.key?(k)
    @held[k] = v
  end

  def flush
    keep = @fault == :flush_skips_last ? 1 : 0
    write_back_oldest while @held.size > keep
  end

  private

  def write_back_oldest
    k, v = @held.first
    return if k.nil?

    @held.delete(k)
    @disk[k] = v unless @fault == :write_back_loses
  end
end
