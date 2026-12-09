#!/usr/bin/env python3
"""The push paths of .github/workflows/kernel-big.yml cover what `lake build KernelBig` reads.

usage: kernel_big_paths.py            (from the repository root)

KernelBig is not a default Lake target; its workflow runs on a push only when a listed path
changes. This computes the import closure of formal/Cert/KernelBig.lean over the packages of
formal/ and fails if a module of it, or a package's Lake configuration, matches no listed
path: a module added to the closure must be added to the workflow."""
import fnmatch, os, re, sys

WORKFLOW = ".github/workflows/kernel-big.yml"
PACKAGES = ["formal/Cert", "formal/SpockIR", "formal/Composed", "formal/TypedTLA"]
CONFIG = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]

def push_paths():
    """The quoted entries of the `paths:` list under `push:`."""
    paths, inside = [], False
    for line in open(WORKFLOW):
        s = line.strip()
        if s == "paths:":
            inside = True
        elif inside and s.startswith("- "):
            paths.append(s[2:].strip().strip('"'))
        elif inside and s and not s.startswith("#"):
            break
    return paths

def source(module):
    for pkg in PACKAGES:
        p = os.path.join(pkg, module.replace(".", "/") + ".lean")
        if os.path.exists(p):
            return p
    return None  # Lean's own library

def closure(module, seen):
    p = source(module)
    if p is None or p in seen:
        return
    seen.add(p)
    for line in open(p):
        m = re.match(r"\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)", line)
        if m:
            closure(m.group(1), seen)

def covered(path, patterns):
    # fnmatch's `*` crosses `/`, so `dir/**` matches everything under dir.
    return any(fnmatch.fnmatchcase(path, pat) for pat in patterns)

def main():
    patterns = push_paths()
    if not patterns:
        sys.exit(f"{WORKFLOW}: no push paths found")
    files = set()
    closure("KernelBig", files)
    if "formal/Cert/KernelBig/Ewd840.lean" not in files:
        sys.exit("the import closure of KernelBig does not reach KernelBig/Ewd840.lean")
    used = sorted({pkg for pkg in PACKAGES for f in files if f.startswith(pkg + "/")})
    need = sorted(files) + [os.path.join(pkg, c) for pkg in used for c in CONFIG
                            if os.path.exists(os.path.join(pkg, c))]
    missing = [f for f in need if not covered(f, patterns)]
    for f in missing:
        print(f"{WORKFLOW}: no push path covers {f}")
    print(f"kernel-big paths: {len(need)} files in KernelBig's closure, {len(missing)} not covered")
    sys.exit(1 if missing else 0)

if __name__ == "__main__":
    main()
