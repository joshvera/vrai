// The write-behind cache of crates/spock_trace/tests/drive/cache.spock, in Quint, for
// quint-connect-ts. A key absent from a map is "none".
module cache {
  pure val KEYS = Set("a", "b", "c")
  pure val VALS = Set("x", "y")

  var durable: str -> str
  var pending: str -> str

  action init = all { durable' = Map(), pending' = Map() }

  action Put = {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    all { pending' = pending.put(k, v), durable' = durable }
  }

  // The cache writes one held-back key to disk, whenever it likes.
  action WriteBack = {
    nondet k = KEYS.oneOf()
    all {
      pending.keys().contains(k),
      durable' = durable.put(k, pending.get(k)),
      pending' = pending.keys().exclude(Set(k)).mapBy(j => pending.get(j)),
    }
  }

  // The test asks for every held-back key to be written.
  action Flush = all {
    durable' = durable.keys().union(pending.keys())
      .mapBy(k => if (pending.keys().contains(k)) pending.get(k) else durable.get(k)),
    pending' = Map(),
  }

  // A put of a key not held back needs room: at most two keys are held back.
  action PutBounded = {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    all {
      pending.keys().contains(k) or pending.keys().size() < 2,
      pending' = pending.put(k, v),
      durable' = durable,
    }
  }

  // The models of cache.spock: `hook`, `background` and `bounded`.
  action onRequest = any { Put, Flush }
  action onItsOwn = any { Put, WriteBack }
  action onBounded = any { PutBounded, Flush }
}
