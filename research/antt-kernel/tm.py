import os, resource, signal, subprocess, sys, time
# usage: tm.py LABEL TIMEOUT cmd...  -> prints "LABEL rc wall_s maxrss_MB"
# TM_MAX_MB (default 10000) kills the child once its resident set passes the cap, so an
# out-of-memory rung reports rc=memcap instead of taking down a 16 GB CI runner.
label, tmo, cmd = sys.argv[1], float(sys.argv[2]), sys.argv[3:]
cap_kb = int(os.environ.get("TM_MAX_MB", "10000")) * 1024


def rss_kb(pid):
    try:
        with open(f"/proc/{pid}/status") as f:
            return next(int(l.split()[1]) for l in f if l.startswith("VmRSS:"))
    except (OSError, StopIteration):
        return 0


t = time.monotonic()
p = subprocess.Popen(cmd, stdout=sys.stdout, stderr=subprocess.STDOUT)
rc = None
while rc is None:
    try:
        rc = p.wait(timeout=0.5)
    except subprocess.TimeoutExpired:
        if time.monotonic() - t > tmo:
            p.kill(); p.wait(); rc = "timeout"
        elif rss_kb(p.pid) > cap_kb:
            p.kill(); p.wait(); rc = "memcap"
w = time.monotonic() - t
m = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
print(f"RESULT {label} rc={rc} wall={w:.2f}s maxrss={m:.0f}MB", file=sys.stderr)
