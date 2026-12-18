import resource, subprocess, sys, time
# usage: tm.py LABEL TIMEOUT cmd...  -> prints "LABEL rc wall_s maxrss_MB"
label, tmo, cmd = sys.argv[1], float(sys.argv[2]), sys.argv[3:]
t = time.monotonic()
try:
    rc = subprocess.run(cmd, timeout=tmo, stdout=sys.stdout, stderr=subprocess.STDOUT).returncode
except subprocess.TimeoutExpired:
    rc = 'timeout'
w = time.monotonic() - t
m = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
print(f"RESULT {label} rc={rc} wall={w:.2f}s maxrss={m:.0f}MB", file=sys.stderr)
