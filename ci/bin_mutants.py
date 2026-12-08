#!/usr/bin/env python3
"""Damages a binary certificate (spock check --certificate X.bin, F0014) in ways that must not
pass: a node naming another table entry, an edge to another node, a dropped node, a changed
value byte, a cut-off file. Each copy must make spockcert fail or refuse; exits 1 if one passes.

    bin_mutants.py SPOCKCERT CERT.bin OUTDIR IR.json
"""
import os
import struct
import subprocess
import sys


def layout(d):
    """Offsets of the parts of a binary certificate."""
    assert d[:8] == b"SPOCKCRT"
    h = struct.unpack_from("<Q", d, 16)[0]
    p = 24 + h
    t = struct.unpack_from("<Q", d, p)[0]
    ends_at = p + 8
    table_at = ends_at + 8 * t
    table_len = struct.unpack_from("<Q", d, table_at - 8)[0] if t else 0
    p = table_at + table_len
    n = struct.unpack_from("<Q", d, p)[0]
    nodes_at = p + 8
    edge_ends_at = nodes_at + 4 * n
    m_at = edge_ends_at + 8 * n
    m = struct.unpack_from("<Q", d, m_at)[0]
    return dict(t=t, table_at=table_at, table_len=table_len, n=n, nodes_at=nodes_at,
                edge_ends_at=edge_ends_at, m=m, targets_at=m_at + 8)


def mutants(d):
    L = layout(d)
    n, m = L["n"], L["m"]
    ids = struct.unpack_from(f"<{n}I", d, L["nodes_at"])
    if n >= 2 and ids[0] != ids[1]:
        x = bytearray(d)
        struct.pack_into("<I", x, L["nodes_at"], ids[1])
        yield "node_other_entry", bytes(x)
    if m >= 1 and n >= 2:
        x = bytearray(d)
        t0 = struct.unpack_from("<I", d, L["targets_at"])[0]
        struct.pack_into("<I", x, L["targets_at"], (t0 + 1) % n)
        yield "edge_other_node", bytes(x)
    x = bytearray(d)
    struct.pack_into("<I", x, L["nodes_at"] + 4 * (n - 1), L["t"])
    yield "node_past_table", bytes(x)
    # A byte inside the table after a 2 (an Int tag, or a varint byte): changed by 2.
    tb = L["table_at"]
    for i in range(tb, tb + L["table_len"] - 1):
        if d[i] == 2 and d[i + 1] < 0x7e:
            x = bytearray(d)
            x[i + 1] += 2
            yield "table_byte_changed", bytes(x)
            break
    yield "truncated", d[: len(d) - 3]


def main():
    cert, path, out, ir = sys.argv[1:5]
    os.makedirs(out, exist_ok=True)
    d = open(path, "rb").read()
    base = os.path.splitext(os.path.basename(path))[0]
    bad = 0
    for name, x in mutants(d):
        f = os.path.join(out, f"{base}__{name}.bin")
        open(f, "wb").write(x)
        r = subprocess.run([cert, "--ir", ir, f], capture_output=True, text=True)
        passed = r.returncode == 0 and ": pass" in r.stdout
        print(f"{base} {name}: {'PASSED' if passed else 'caught'}: {r.stdout.strip()[:160]}")
        bad += passed
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
