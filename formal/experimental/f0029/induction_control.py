"""Build the predeclared negative Surface controls, outside the prover."""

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


if __name__ == "__main__":
    if sys.argv[1] == "--later-start":
        later_start(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        control(Path(sys.argv[1]), Path(sys.argv[2]))
