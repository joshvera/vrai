/** The write-behind cache of the spock-trace drive tests, with the faults the comparison
 * needs. It holds at most `capacity` keys back. When full, a put of another key first writes
 * the oldest back (a step of its own), or, with `refuse`, is refused. It logs nothing; a
 * listener on `onWriteBack` hears each write-back. */
export class Cache {
  constructor({ capacity, refuse = false, fault } = {}) {
    this.capacity = capacity;
    this.refuse = refuse;
    this.fault = fault;
    this.disk = new Map();
    this.held = new Map(); // oldest first
    this.onWriteBack = () => {};
  }

  /** False when refused. */
  put(k, v) {
    const full = this.capacity !== undefined && this.held.size >= this.capacity && !this.held.has(k);
    if (full && this.refuse) return false;
    if (full) this.writeBackOldest();
    this.held.set(k, v);
    return true;
  }

  writeBackOldest() {
    const oldest = this.held.keys().next();
    if (oldest.done) return;
    const v = this.held.get(oldest.value);
    this.held.delete(oldest.value);
    if (this.fault !== "write_back_loses") this.disk.set(oldest.value, v);
    this.onWriteBack();
  }

  flush() {
    const keep = this.fault === "flush_skips_last" ? 1 : 0;
    while (this.held.size > keep) this.writeBackOldest();
  }
}
