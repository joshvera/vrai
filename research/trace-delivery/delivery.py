"""Experimental #159 delivery probes for the raw trace stream."""

import argparse
import json
from subprocess import PIPE, Popen

MODEL = "../../spock/crates/spock_trace/tests/drive/cache.spock"
STATE = b'{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}'
INIT = b'{"state":' + STATE + b'}\n'
FLUSH = b'{"action":"State::flush","args":[],"state":' + STATE + b'}\n'
BAD = FLUSH.replace(b"null", b'"x"', 1)

# Events acknowledged before the barrier, then the trigger (None means EOF).
CASES = {
    "initial": ([], INIT),
    "intermediate": ([INIT], FLUSH),
    "divergence": ([INIT], BAD),
    "final": ([INIT, FLUSH], None),
}


def acknowledge(child, event, number):
    child.stdin.write(event)
    child.stdin.flush()
    reply = child.stdout.readline()
    outcome = json.loads(reply)["outcome"]
    if not reply.endswith(b"\n") or (outcome["kind"], outcome["line"]) != ("took", number):
        raise RuntimeError(f"expected took@{number}, got {reply!r}")
    return reply


def observe(command, prefix, trigger, close):
    with Popen(command, stdin=PIPE, stdout=PIPE) as child:
        data = b"".join(acknowledge(child, event, i) for i, event in enumerate(prefix, 1))
        if close:
            child.stdout.close()  # sole reader, before releasing the trigger
        if trigger is None:
            child.stdin.close()
        elif not close and trigger != BAD:
            data += acknowledge(child, trigger, len(prefix) + 1)
            child.stdin.close()
        else:
            # Event failure or delivered divergence must exit without EOF.
            child.stdin.write(trigger)
            child.stdin.flush()
        if not close:
            data += child.stdout.read()
        status = child.wait(timeout=10)

    replies = [json.loads(line)["outcome"] for line in data.splitlines()]
    return status, data, [(o["kind"], o.get("line")) for o in replies]


def check_pair(command, phase, prefix, trigger):
    for close in (False, True):
        status, data, replies = observe(command, prefix, trigger, close)
        acks = [str(n) for kind, n in replies if kind == "took"]
        terminal = [kind for kind, _ in replies if kind != "took"]
        print(phase, "closed" if close else "open", status, len(data),
              ",".join(acks) or "-", ",".join(terminal) or "-", flush=True)

        # Pin observed behavior, including the lost divergence status.
        expected = [("took", i + 1) for i in range(len(prefix))]
        if not close:
            if trigger in (INIT, FLUSH):
                expected.append(("took", len(prefix) + 1))
            expected.append(("diverges", 2) if trigger == BAD else ("matches", None))
        code = 14 if not close and trigger == BAD else 0
        if status != code or replies != expected or (data and not data.endswith(b"\n")):
            raise SystemExit(f"expected exit {code}, {expected}, received {data!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true")
    parser.add_argument("binary")
    parser.add_argument("phase", choices=["all", *CASES])
    args = parser.parse_args()
    command = [args.binary, "trace", "check", "--stream", "--model", "hook", MODEL]
    print("phase reader exit stdout_bytes took_lines terminal")
    for phase, (prefix, trigger) in CASES.items():
        if args.phase in ("all", phase):
            check_pair(command, phase, prefix, trigger)


if __name__ == "__main__":
    main()
