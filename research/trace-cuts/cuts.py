"""Observe #159 with a fresh producer and checker for each byte prefix."""

import argparse
import json
import sys
from itertools import groupby
from subprocess import PIPE, Popen

MODEL = "../../spock/crates/spock_trace/tests/drive/cache.spock"
STATE = b'{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}'
INIT = b'{"state":' + STATE + b'}\n'
FLUSH = b'{"action":"State::flush","args":[],"state":' + STATE + b'}\n'
VALID = INIT + FLUSH
BAD = INIT + FLUSH.replace(b"null", b'"x"', 1)

# Hold the write end open until the supervisor releases or kills us.
PRODUCER = """
import os
import sys
out = os.fdopen(1, "wb")
out.write(bytes.fromhex(sys.argv[1]))
out.flush()
out.write(bytes.fromhex(sys.argv[2]))
print("ready", file=sys.stderr, flush=True)
sys.stdin.buffer.read(1)
"""


def outcome(line):
    event = json.loads(line)["outcome"]
    return event["kind"] + (f'@{event["line"]}' if event.get("line") is not None else "")


def observe(command, data, fault=None):
    # On early death, the rest of the intended trace is still in userspace.
    pending = VALID[len(data):] if fault == "kill" else b""
    with Popen([sys.executable, "-S", "-c", PRODUCER, data.hex(), pending.hex()],
               stdin=PIPE, stdout=PIPE, stderr=PIPE) as writer:
        # These fixtures fit in a single pipe buffer, even before the reader starts.
        if writer.stderr.readline() != b"ready\n":
            raise RuntimeError("producer failed before flush")
        with open("/dev/full", "wb") as full, Popen(
            command, stdin=writer.stdout, stdout=full if fault == "full" else PIPE
        ) as checker:
            writer.stdout.close()
            if fault == "kill":
                writer.kill()
            if fault == "close":
                # EOF is still impossible. Close the only reader after both replies.
                answers = [outcome(checker.stdout.readline()) for _ in range(2)]
                checker.stdout.close()
            writer.stdin.close()
            producer = writer.wait()
            if fault != "close":
                answers = [] if fault == "full" else list(map(outcome, checker.stdout))
            return f"{producer} {checker.wait()} {','.join(answers) or '-'}"


def run(binary):
    command = [binary, "trace", "check", "--stream", "--model", "hook", MODEL]
    print("case bytes producer checker outcomes")
    cuts = range(len(VALID) + 1)
    for result, offsets in groupby(cuts, lambda n: observe(command, VALID[:n])):
        group = list(offsets)
        print("valid", f"{group[0]}..{group[-1]}", result)

    for name, data, fault in [
        ("divergent", BAD, None),
        ("drop-final", BAD[:len(INIT)], None),
        ("invalid-utf8", INIT + b"\xff\n", None),
        ("kill-init", INIT, "kill"),
        ("kill-mid", INIT + b'{"action":', "kill"),
        ("kill-all", VALID, "kill"),
        ("full-first", BAD, "full"),
        ("close-final", VALID, "close"),
    ]:
        print(name, len(data), observe(command, data, fault))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True,
                        help="run the experimental truncation fixtures")
    parser.add_argument("binary")
    run(parser.parse_args().binary)
