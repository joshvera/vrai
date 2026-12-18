"""Tries candidate proof terms for each VC of ewd-vc/antt/src/Ewd.antt (a template with TACTIC_<name>),
the way a proof generator would: first candidate for all, then the next for the refused ones.
Usage: python3 -I search.py ANTT_BIN PROJECT_DIR OUT_FILE"""
import json, subprocess, sys, os, re, time
antt, proj, outp = sys.argv[1], os.path.abspath(sys.argv[2]), sys.argv[3]
tmpl = open(os.path.join(proj, 'src', 'Ewd.tmpl')).read()
names = re.findall(r'TACTIC_(\w+)', tmpl)
G = 'grind linear'
def inv_by(d):  # proof of `inv y` given a choice-tree term d for the disjunction
    return f'({G}, {d})'
DIS = f'first_of (inl ({G}), inr (inl ({G})), inr (inr (inl ({G})))), inr (inr (inr ({G}))))'
SPLIT = (f'elim hI.2.1 [ inl a ↦ {DIS} | inr b ↦ elim b [ inl bb ↦ {DIS} '
         f'| inr c ↦ elim c [ inl cc ↦ {DIS} | inr t ↦ {DIS} ] ] ]')
def full(invpart):
    return f'(({G}, {G}, {invpart}, {G}), {G})'
cands = [
    ('grind on each field', full(G)),
    ('grind on each field, disjunct chosen by first_of', full(inv_by(DIS))),
    ('case split on the old disjunct, then first_of', full(inv_by(SPLIT))),
]
proved = {}
for label, term in cands:
    todo = [n for n in names if n not in proved]
    if not todo: break
    src = tmpl
    for n in names:
        src = src.replace(f'TACTIC_{n}', proved[n][1] if n in proved else term)
    open(os.path.join(proj, 'src', 'Ewd.antt'), 'w').write(src)
    t0 = time.time()
    r = subprocess.run([antt, 'report', os.path.join(proj, 'src', 'Ewd.antt')], capture_output=True, text=True, cwd=proj)
    wall = time.time() - t0
    rep = json.loads(r.stdout)
    decls = {d['name']: d for d in rep.get('declarations', [])} if 'declarations' in rep else {}
    ok = [n for n in todo if decls.get(f'vc_{n}', {}).get('status') == 'admitted']
    for n in ok: proved[n] = (label, term)
    print(f'{label}: {len(ok)} of {len(todo)} newly proved; run {wall:.1f} s', flush=True)
json.dump({n: proved[n][0] for n in names if n in proved}, open(outp, 'w'), indent=1)
print('unproved:', [n for n in names if n not in proved])
