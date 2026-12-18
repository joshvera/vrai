import re, subprocess, sys
U = {'s': 1, 'ms': 1e-3, 'μs': 1e-6, 'us': 1e-6, 'ns': 1e-9}
out = subprocess.run(['lean', '-Dprofiler=true', '-Dprofiler.threshold=0'] + sys.argv[1:], capture_output=True, text=True)
txt = out.stdout + out.stderr
errs = [l for l in txt.splitlines() if 'error' in l]
cum = txt.split('cumulative profiling times:')[-1]
d = {m.group(1): float(m.group(2)) * U[m.group(3)] for m in re.finditer(r'\t(.+?) ([\d.]+)(s|ms|μs|us|ns)\n', cum + '\n')}
work = sum(v for k, v in d.items() if k not in ('import', 'initialization'))
print(f"rc={out.returncode} errors={len(errs)} work_ms={work*1000:.1f} tactic_ms={d.get('tactic execution',0)*1000:.1f} kernel_ms={d.get('type checking',0)*1000:.1f} elab_ms={d.get('elaboration',0)*1000:.1f}")
for e in errs[:5]: print(e)
