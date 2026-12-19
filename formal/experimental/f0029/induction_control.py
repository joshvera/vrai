"""Build the predeclared negative Surface controls, outside the prover."""

import json
from pathlib import Path
import sys


def control(source: Path, target: Path) -> None:
    text = source.read_text()
    marker = "    fn tx_lifecycle(self) -> Bool {"
    invariant = "invariants = [State::tx_lifecycle];"
    if text.count(marker) != 1 or text.count(invariant) != 2:
        raise ValueError("unexpected snapshot input")
    predicate = "    fn no_open(self) -> Bool { self.tx.is_empty() }\n\n"
    target.write_text(text.replace(marker, predicate + marker).replace(
        invariant, "invariants = [State::tx_lifecycle, State::no_open];", 1))


def later_start(source: Path, target: Path) -> None:
    text = source.read_text()
    marker = "    action next(self) -> State {"
    selection = "    next = State::next;"
    if text.count(marker) != 1 or text.count(selection) != 1:
        raise ValueError("unexpected handshake input")
    predicate = "    fn initially_zero(self) -> Bool { self.rdy == 0 }\n\n"
    target.write_text(text.replace(marker, predicate + marker).replace(
        selection, selection + "\n    invariants = [State::initially_zero];"))


def table_controls(source: Path, directory: Path) -> None:
    text = source.read_text()
    write = "self.x.update(p, 1)"
    if text.count(write) != 1:
        raise ValueError("unexpected write action")
    for case, rhs in [("wrong", "0"), ("missing", "self.x[N]")]:
        (directory / f"{case}.spock").write_text(text.replace(write, f"self.x.update(p, {rhs})"))


def message_controls(source: Path, directory: Path) -> None:
    text = source.read_text()
    method = "    fn validity(self) -> Bool {"
    selection = "    assumptions = [n_is_natural];"
    receive = "self.rcvd[p] | more"
    send = "YesFrom(p)"
    if any(text.count(marker) != 1 for marker in (method, selection, receive, send)):
        raise ValueError("unexpected message input")
    predicate = ("    fn received(self) -> Bool {\n"
                 "        all p: Proc { all m in self.rcvd[p] { m in self.sent } }\n"
                 "    }\n\n")
    receipt = text.replace(method, predicate + method).replace(
        selection, selection + "\n    invariants = [State::received];")
    (directory / "receipt.spock").write_text(receipt)
    (directory / "sender.spock").write_text(text.replace(send, "YesFrom(3)"))
    (directory / "unsent.spock").write_text(receipt.replace(
        receive, f"({receive}) | {{YesFrom(p), NoFrom(p)}}"))


def parametric_control(source: Path, directory: Path) -> None:
    text = source.read_text()
    guard = " && self.not_committed()"
    if text.count(guard) != 1:
        raise ValueError("unexpected abort guard")
    (directory / "mutant.spock").write_text(text.replace(guard, ""))
    # Zero-based keys and paths through the declared nullary sum.
    prepared = [True, False]
    committed = [True, True, False]
    aborted = [True, True, True]
    witness = {
        "size": 2,
        "initial": [False],
        "writes": [[0, prepared], [1, prepared], [0, committed], [1, aborted]],
    }
    (directory / "witness.json").write_text(json.dumps(witness) + "\n")


if __name__ == "__main__":
    if sys.argv[1] == "--later-start":
        later_start(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "--tables":
        table_controls(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "--messages":
        message_controls(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "--parametric":
        parametric_control(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        control(Path(sys.argv[1]), Path(sys.argv[2]))
