"""Compile the checked-in #273 invocation and audit every expected theorem report."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from experiment import AXIOMS, compile_module, prove, prove_bridge, require

MODULE = "experimental.invocation.Proof"
WITHOUT_CHOICE = "int_ok no_fields ctor_ok singleton_ok fields_ok row_ok".split()
THEOREMS = (
    WITHOUT_CHOICE
    + """
valid_type answered expand_ok sound
returnsRows_ok verify_sound load_capture initial_result read_result write_result done_result
read_facts write_facts done_facts closed_cover accepted captured_safe verify_of_load
invocation_accepted invocation_safe
""".split()
)


def audit(log: str) -> None:
    expected = []
    for name in THEOREMS:
        theorem = f"'Pipeline.Lowering.NativeCover.{name}'"
        if name == "answered":
            expected.append(f"{theorem} does not depend on any axioms")
        else:
            axioms = "[propext, Quot.sound]" if name in WITHOUT_CHOICE else AXIOMS
            expected.append(f"{theorem} depends on axioms: {axioms}")
    require(log.splitlines() == expected, f"unexpected axiom reports for {MODULE}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.parse_args()
    with TemporaryDirectory(prefix="invocation-273-") as temp:
        out = Path(temp)
        prove(out, "Certificate273.IRClosure")
        prove_bridge(out)
        audit(compile_module(out, MODULE))
        print(f"Verified 9 bridge and {len(THEOREMS)} invocation axiom reports")
