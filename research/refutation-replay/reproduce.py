"""Repeat the experimental clock observation with the pinned local tools."""

import argparse
import json
import subprocess
from pathlib import Path

from replay import HERE, REQUEST, check_report, encode, inputs, read, require, sha, verify


def capture(spock: Path, ast: Path, out: Path) -> None:
    request, source = inputs()

    def check_tools() -> None:
        require(sha(read(spock)) == request["spock"]["sha256"], "Spock binary")
        require(sha(read(ast)) == request["ast_dump"]["sha256"], "AST exporter")

    def run(tool: Path, args: list[str], code: int = 0) -> subprocess.CompletedProcess:
        result = subprocess.run([tool.absolute(), *args], cwd=out, env=request["environment"],
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=10)
        require(result.returncode == code and not result.stderr, f"unexpected process result {args}")
        return result

    check_tools()
    out.mkdir()
    entry = out / request["entry"]
    entry.parent.mkdir()
    entry.write_bytes(source)
    version = run(spock, ["--version"]).stdout
    require(version == (request["spock"]["version"] + "\n").encode(), "CLI version")
    graph = run(ast, request["graph"]).stdout
    (out / "graph.json").write_bytes(graph)
    require(sha(graph) == request["graph_sha256"], "source graph")
    require(not run(spock, request["export"]).stdout, "IR stdout")
    ir = read(out / "ir.json")
    require(sha(ir) == request["ir_sha256"], "IR digest")
    require(read(entry) == source, "source before search")
    result = run(spock, request["check"], 13)
    check_tools()
    require(read(entry) == source, "source after search")
    evidence = out / "evidence"
    evidence.mkdir()
    (evidence / "report.json").write_bytes(result.stdout)
    manifest = dict(request_sha256=REQUEST, source_sha256=sha(source), graph_sha256=sha(graph),
                    ir_sha256=sha(ir), stdout_sha256=sha(result.stdout),
                    stderr=result.stderr.decode(), exit=result.returncode)
    (evidence / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    fresh = check_report(result.stdout, request)
    require(encode(fresh) == encode(verify(HERE / "evidence")), "witness changed")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    for name in ("spock", "ast", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    try:
        capture(args.spock, args.ast, args.out)
    except (ValueError, OSError, RecursionError, subprocess.SubprocessError) as error:
        print(f"unknown: {error}")
        return 1
    print("experimental witness reproduced (excluding elapsed time)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
