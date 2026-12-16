"""MultiPaxos #40. Check safety, then demand concrete delivery and completion witnesses."""
import argparse
import json
from pathlib import Path
import subprocess


def inputs(source: str) -> dict[str, str]:
    start, marker, rest = source.partition("model small {")
    # The replica declarations contain braces. Scope the edit to the entire small entry.
    body, end, tail = rest.partition("\n}")
    bound = "const MAX_BALLOT = 2;"
    if not marker or not end or body.count(bound) != 1:
        raise ValueError("expected small with MAX_BALLOT = 2")
    scaled = start + marker + body.replace(bound, "const MAX_BALLOT = 3;") + end + tail
    cases = {"scaled": scaled, "small": source}
    # Each extra negated step property must fail on the intended transition.
    # Blocking delivery or manufacturing a new vote cannot satisfy both controls.
    delivery = """
        !exists r: Replica, w: Write, rd: Read {
            self.node[r].leader != Some(r)
                && self.node[r].commit_up_to == 0
                && self.node[r].insts[1].cmd == Some(VOTE)
                && self.node[r].insts[1].voted.cmd == Some(VOTE)
                && next.node[r].commit_up_to == 1
                && next.node[r].insts[1].status == Committed
                && next.node[r].insts[1].cmd == Some(Put(w))
                && next.node[r].insts[1].voted == self.node[r].insts[1].voted
                && next.node[r].kvalue == Some(w)
        }"""
    finish = """
        !exists w: Write, rd: Read {
            next.terminated()
                && next.ack_pos(Put(w)) < next.req_pos(Get(rd))
                && next.result_of(Get(rd)) == Some(w)
        }"""
    for name, predicate in [("matching", delivery.replace("VOTE", "Put(w)")),
                            ("stale", delivery.replace("VOTE", "Get(rd)")), ("finish", finish)]:
        probe = "    fn no_witness(self, next: State) -> Bool {" + predicate + "\n    }\n"
        impl = "impl State {"
        cases[name] = (scaled.replace(impl, impl + "\n" + probe, 1)
                       .replace(marker, marker + "\n    step_properties = [State::no_witness];", 1))
    return cases


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("spock", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--lower-only", action="store_true")
    args = parser.parse_args()
    args.out.mkdir()
    for name, source in inputs(args.source.read_text()).items():
        path = args.out / f"{name}.spock"
        path.write_text(source)
        cmd = [args.spock, "check", path, "--model", "small", "--no-config", "--no-cache", "--workers", "1"]
        if args.lower_only:
            subprocess.run([*cmd, "--ir-json", args.out / f"{name}.ir.json"], check=True)
            continue
        raw = args.out / f"{name}.json"
        with raw.open("wb") as stdout:
            run = subprocess.run([*cmd, "--ignore-expect", "--json"], stdout=stdout)
        report = json.loads(raw.read_bytes())
        print(name, run.returncode, report["outcome"], report["distinct"], report["depth"], flush=True)
        if report["model"] != "small" or report["unchecked"] != [] or report["distinct"] <= 0:
            raise SystemExit(f"{name}: incomplete search")
        if name in ("scaled", "small"):
            if run.returncode != 0 or report["outcome"] != {"kind": "ok"}:
                raise SystemExit(f"{name}: expected complete success, see {raw}")
            continue
        action = "State::handle_accept_replies" if name == "finish" else "State::handle_commit_notice"
        if (run.returncode != 13 or report["outcome"] != {"kind": "step_property", "name": "State::no_witness"}
                or not report["trace"] or report["trace"][-1]["action"] != action):
            raise SystemExit(f"{name}: missing witness, see {raw}")


if __name__ == "__main__":
    main()
