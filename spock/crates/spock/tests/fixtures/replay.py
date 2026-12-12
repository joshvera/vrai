"""Protocol 1 cache adapter for replay.rs. stdin and stdout are the checker pipes."""

import json
import os
from pathlib import Path
import signal
import sys


def main(mode: str) -> None:
    disk, held = {}, {}
    with open("requests.jsonl", "wb") as requests:
        for line in sys.stdin.buffer:
            assert line.endswith(b"\n")
            requests.write(line)
            request = json.loads(line)
            if "protocol" in request:
                assert request["protocol"] == 1 and len(request["inputs"]) == 7
                # Capture must already be running from its snapshot.
                if "snapshot" in sys.argv:
                    Path("cache.spock").unlink()
                continue
            if "done" in request:
                if mode == "kill":
                    os.kill(os.getpid(), signal.SIGKILL)
                assert not sys.stdin.buffer.read(), "output after done"
                Path("received.json").write_bytes(line)
                sys.exit(14 if request["done"].get("failure") == "conformance" else 0)
            if "start" in request:
                disk = dict.fromkeys("abc")
                held = dict.fromkeys("abc")
                answer = {}
            else:
                call = request["apply"]
                if call["action"] == "State::put":
                    key, value = call["args"]
                    held[key] = value
                else:
                    assert call == {"action": "State::flush", "args": []}
                    if mode == "pipe" and held["c"] is not None:
                        # Drop the only reader before sending the reply that triggers done.
                        # Python's standard streams do not own their descriptors.
                        os.close(sys.stdin.fileno())
                        sys.stdin.buffer.close()
                    for key in "abc" if mode == "good" else "ab":
                        if held[key] is not None:
                            disk[key], held[key] = held[key], None
                answer = {"applied": "refused" if mode == "refused" else "took"}
                if mode == "saw":
                    answer["saw"] = [{"durable": disk, "pending": held}]
            if mode != "omit" or "start" in request:
                answer["state"] = {"durable": disk, "pending": held}
            wire = json.dumps(answer)
            if mode == "duplicate":
                wire = wire.replace('"a":', '"a": null, "a":', 1)
            print(wire, flush=True)
            if sys.stdin.buffer.closed:
                return
    raise RuntimeError("EOF before done")


if __name__ == "__main__":
    main(sys.argv[1])
