"""Verify the experimental replay pins from the testbed's generated input declarations."""

import argparse
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys

from replay import MODELS, PROBE_DOMAIN_SHA256, encode, frozen, jsonl, sha256


def verify(repo: Path) -> list[dict]:
    pins, _ = frozen()
    revision = pins["testbed"]
    domains = []
    for target, model, width in MODELS:
        blob = f"{revision}:crates/drivers/{target}/src/generated.rs"
        source = subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, "show", blob], text=True,
        )
        declarations = re.findall(r'^const INPUTS: &str = r#"(.+)"#;$', source, re.MULTILINE)
        if len(declarations) != 1:
            raise ValueError(f"expected one INPUTS declaration in {blob}")
        domain = [
            {"action": action, "args": args}
            for action, argument_domains in json.loads(declarations[0])
            for args in product(*argument_domains)
        ]
        digest = sha256(encode(domain))
        if len(domain) != width or len({encode(entry) for entry in domain}) != width:
            raise ValueError(f"{model}: expected {width} distinct probes")
        if digest != PROBE_DOMAIN_SHA256[model]:
            raise ValueError(f"{model}: probe domain SHA-256 {digest} differs from pin")
        domains.append({"model": model, "probes": width, "sha256": digest, "source": blob})
    if len(domains) != 3:
        raise ValueError("expected three probe domains")
    return domains


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", required=True, action="store_true",
                        help="verify experimental replay pins")
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    sys.stdout.buffer.write(jsonl(verify(args.repo)))
