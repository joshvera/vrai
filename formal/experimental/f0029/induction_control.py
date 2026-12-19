"""Build the predeclared negative surface control, outside the prover."""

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


if __name__ == "__main__":
    control(Path(sys.argv[1]), Path(sys.argv[2]))
