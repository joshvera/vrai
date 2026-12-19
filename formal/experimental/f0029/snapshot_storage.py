"""Disk-backed candidate set for experimental-snapshot-storage. No verdict."""

from collections.abc import Iterator
from contextlib import closing
from pathlib import Path
import resource
import sqlite3
import sys
import time

PAGE = 4096
DB = Path("states.db")
QUEUE = Path("queue")
EDGES = Path("edges")


def connect() -> sqlite3.Connection:
    db = sqlite3.connect(DB)
    db.execute("PRAGMA cache_size=-1024")
    db.execute("PRAGMA temp_store=FILE")
    db.execute("PRAGMA mmap_size=0")
    return db


def pending(db: sqlite3.Connection, done: int) -> list[bytes]:
    if done < 0:
        return [b"-"]  # request init once
    return [key for (key,) in db.execute(
        "SELECT key FROM states WHERE id > ? ORDER BY id LIMIT ?", (done, PAGE)
    )]


def replies(batch: list[bytes]) -> Iterator[list[bytes]]:
    # Require one complete reply per key, in the original order. A short
    # or malformed page must roll back both the queue and the cursor.
    with EDGES.open("rb") as source:
        for key in batch:
            line = source.readline()
            src, *targets = line.rstrip(b"\n").split(b" ")
            if src != key or not line.endswith(b"\n") or not targets or not all(targets):
                raise ValueError("missing or malformed page")
            yield targets
        if source.read(1):
            raise ValueError("unexpected extra row")


def ingest(db: sqlite3.Connection, batch: list[bytes]) -> int:
    edges = 0
    for targets in replies(batch):
        db.executemany("INSERT OR IGNORE INTO states(key) VALUES (?)",
                       ((v,) for v in targets))
        edges += len(targets)
    return edges


def storage_controls(db: sqlite3.Connection) -> None:
    # Fail after a real insertion. Reusing that row would silently skip
    # a state at the next page boundary.
    for data in (b"a b\n", b"a b\nc a\n", b"a b\nb c\nc d\n"):
        EDGES.write_bytes(data)
        try:
            with db:
                ingest(db, [b"a", b"b"])
        except ValueError:
            if db.execute("SELECT 1 FROM states LIMIT 1").fetchone() is not None:
                raise RuntimeError("committed an incomplete page")
        else:
            raise RuntimeError("accepted broken page")
    EDGES.unlink()


def next_page(limit: int) -> None:
    with closing(connect()) as db:
        if not DB.stat().st_size:
            db.execute("CREATE TABLE states(id INTEGER PRIMARY KEY, key BLOB NOT NULL UNIQUE)")
            db.execute("CREATE TABLE progress(done INTEGER, edges INTEGER, pages INTEGER, start REAL)")
            with db:
                db.execute("INSERT INTO progress VALUES (-1,0,0,?)", (time.monotonic(),))
            storage_controls(db)
        done, edges, pages, start = db.execute("SELECT * FROM progress").fetchone()
        if EDGES.exists():
            batch = pending(db, done)
            if not batch:
                raise ValueError("empty batch")
            with db:
                n = ingest(db, batch)
                if done < 0:
                    done = 0
                else:
                    done += len(batch)
                    edges += n
                pages += 1
                db.execute("UPDATE progress SET done=?, edges=?, pages=?", (done, edges, pages))
            EDGES.unlink()
        total, = db.execute("SELECT coalesce(max(id),0) FROM states").fetchone()
        QUEUE.unlink(missing_ok=True)
        if total < limit:
            batch = pending(db, done)
            if batch:
                QUEUE.write_bytes(b"\n".join(batch) + b"\n")
    # Reopen the final state set and stream its unique index in key order.
    if not QUEUE.exists():
        with closing(connect()) as db:
            if db.execute("PRAGMA integrity_check").fetchone() != ("ok",):
                raise ValueError("storage integrity failed")
            count = 0
            previous = b""
            for (key,) in db.execute("SELECT key FROM states ORDER BY key"):
                if key <= previous:
                    raise ValueError("corrupt key order")
                count += 1
                previous = key
            if count != total:
                raise ValueError("queue id gap")
            print("readback", count, "unique keys; candidate only, no verdict")
    print(f"pages={pages} rows={total} expanded={done} edges={edges} "
          f"pending={total-max(0,done)} db_bytes={DB.stat().st_size} "
          f"rss_bytes={peak_bytes()} elapsed={time.monotonic()-start:.2f}")


def peak_bytes() -> int:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss if sys.platform == "darwin" else rss * 1024


def probe(prepare: bool) -> None:
    # Regenerate successors at even intervals across the expanded rows.
    # Lookup uses the entire persisted set, including the frontier.
    with closing(connect()) as db:
        done, = db.execute("SELECT done FROM progress").fetchone()
        n = min(PAGE, done)
        if n <= 0:
            return
        ids = (1 + i * (done - 1) // max(1, n - 1) for i in range(n))
        batch = [db.execute("SELECT key FROM states WHERE id=?", (i,)).fetchone()[0]
                 for i in ids]
        if prepare:
            QUEUE.write_bytes(b"\n".join(batch) + b"\n")
            print(f"sample={n} rss_bytes={peak_bytes()}")
            return

        def present(key: bytes) -> bool:
            return db.execute("SELECT 1 FROM states WHERE key=?", (key,)).fetchone() is not None

        count = 0
        for targets in replies(batch):
            if count == 0:
                key = targets[0]
                db.execute("DELETE FROM states WHERE key=?", (key,))
                if present(key):
                    raise RuntimeError("accepted missing successor")
                db.rollback()
            for key in targets:
                if not present(key):
                    raise RuntimeError("missing successor")
                count += 1
        print(f"sample={n} lookups={count} rss_bytes={peak_bytes()}")


if __name__ == "__main__":
    if sys.argv[1] in ("sample", "lookup"):
        probe(sys.argv[1] == "sample")
    else:
        next_page(int(sys.argv[1]))
