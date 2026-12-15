"""Compile the scalar proof and the fresh trial in one private module directory."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from demo import NS, require, stage

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Certificate273"))
from experiment import AXIOMS, compile_module, lean, prove, prove_bridge


def audit(log: str, names: str) -> None:
    expected = [f"'{NS}.Certificate.{name}' depends on axioms: {AXIOMS}"
                for name in names.split()]
    # Lean wraps the long namespace across lines.
    require(log.split() == " ".join(expected).split(), f"unexpected Lean output: {log}")


def run(spock: Path, ast: Path, evidence: Path) -> None:
    stage(spock, ast, evidence)
    with TemporaryDirectory(prefix="scalar-273-") as temp:
        out = Path(temp)
        prove(out, "Certificate273.IRClosure")
        prove_bridge(out)
        audit(compile_module(out, "experimental.scalar.Proof"),
              "raw_of_irReach admitted_iff local_ok parts ir_sound transfer named_source two_impossible zero")
        log = lean(out, "-j1", "-R", str(evidence), str(evidence / "Trial.lean")).decode()
        (evidence / "Trial.log").write_text(log)
        audit(log, "accepted S_safe violation missing_step missing_start same_count direct discarded")
        print(log, end="")
    print("Experimental q=1 certified at source: demo / S::safe")
    print("q=2 violates S::safe, no scalar cover can validate")
    print("Rejected three resealed omissions and a discarded certificate.")
    print("Audited 9 bridge and 17 scalar proofs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("spock", type=Path)
    parser.add_argument("ast", type=Path)
    parser.add_argument("evidence", type=Path)
    args = parser.parse_args()
    run(args.spock.resolve(), args.ast.resolve(), args.evidence.resolve())
