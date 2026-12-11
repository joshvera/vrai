/** A write-behind cache: it holds at most `capacity` keys back, and a put of another key when
 * full first writes the oldest one to disk, a step of its own that no caller asks for. With no
 * capacity it writes back only on `flush`. It logs nothing. */

export type Fault = "write_back_loses" | "flush_skips_last";

export class Cache {
  readonly disk = new Map<string, string>();
  /** Held writes, oldest first (a Map keeps insertion order). */
  readonly held = new Map<string, string>();

  private readonly capacity?: number;
  private readonly fault?: Fault;

  constructor(capacity?: number, fault?: Fault) {
    this.capacity = capacity;
    this.fault = fault;
  }

  put(k: string, v: string): void {
    const full = this.capacity !== undefined && this.held.size >= this.capacity;
    if (full && !this.held.has(k)) this.writeBackOldest();
    this.held.set(k, v);
  }

  private writeBackOldest(): void {
    const oldest = this.held.keys().next();
    if (oldest.done) return;
    const v = this.held.get(oldest.value)!;
    this.held.delete(oldest.value);
    if (this.fault !== "write_back_loses") this.disk.set(oldest.value, v);
  }

  flush(): void {
    const keep = this.fault === "flush_skips_last" ? 1 : 0;
    while (this.held.size > keep) this.writeBackOldest();
  }
}
