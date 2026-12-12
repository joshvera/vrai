"""Protocol 1 cache and Tally adapter for replay.rs. stdin and stdout are the checker pipes."""

import json
import os
from pathlib import Path
import signal
import sys


def main(mode: str) -> None:
    disk, held = {}, {}
    tally = mode.startswith("tally-")
    with open("requests.jsonl", "wb") as requests:
        for line in sys.stdin.buffer:
            assert line.endswith(b"\n")
            requests.write(line)
            request = json.loads(line)
            if "protocol" in request:
                assert request["protocol"] == 1
                if not tally:
                    assert len(request["inputs"]) == 7
                # Capture must already be running from its snapshot.
                if "snapshot" in sys.argv:
                    Path("cache.spock").unlink()
                continue
            if "done" in request:
                if mode == "kill":
                    os.kill(os.getpid(), signal.SIGKILL)
                # Half-close replies first so the checker can verify EOF before it exits.
                os.close(sys.stdout.fileno())
                assert not sys.stdin.buffer.read(), "output after done"
                Path("received.json").write_bytes(line)
                sys.exit(14 if request["done"].get("failure") == "conformance" else 0)
            if tally:
                # The first call gets a deliberately incorrect HTTP total.
                applied = "apply" in request
                state = {"store": {"total": 9 if applied else 0, "counts": [0, 0]}}
                if mode in ("tally-system", "tally-wrong-actions"):
                    state.update(local=[0, 0], sent=[0, 0], ack=[0, 0], display=[0, 0], net={"pending": []})
                answer = {"state": state}
                if applied:
                    answer["applied"] = "took"
                print(json.dumps(answer), flush=True)
                continue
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
            if (
                mode == "trailing"
                and request.get("apply", {}).get("action") == "State::flush"
                and held["c"] is not None
            ):
                wire += "\n" + wire
            print(wire, flush=True)
            if sys.stdin.buffer.closed:
                return
    raise RuntimeError("EOF before done")


if __name__ == "__main__":
    main(sys.argv[1])
