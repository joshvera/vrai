"""Tiers from the allowlist census. Usage: python3 -I tiers.py allow.json modelfeat.json"""
import json, sys, collections
A = json.load(open(sys.argv[1])); MF = json.load(open(sys.argv[2]))
FREE = {'tt', 'elab', 'int64', 'bv', 'refines'}  # refinement is a property, reported below
need = {m: set(v) - FREE for m, v in A.items()}
N = len(need)
c = collections.Counter(x for v in need.values() for x in v)
print(f'models {N} (specs/ {sum(m.startswith("specs_") for m in need)})')
print('models needing each addition:', dict(sorted(c.items(), key=lambda x: -x[1])))
plan = [('prog', 'program context: call, const, bind by id'),
        ('record', 'records, variants, tuples, patterns'),
        ('fail+seq+card', {'fail', 'seqlit', 'sequpd', 'card'}),
        ('collections', {'mapof', 'maps', 'subsets', 'unionall', 'slice', 'seqof', 'sumof'}),
        ('enabled', 'user enabled / steps_to (first-success)'),
        ('recursion', 'recursive fn (fuel)'),
        ('bvcast', 'bit-vector casts')]
have = set(); rows = []
print(f'tier 0 (Typed TLA + elab): {sum(not n for n in need.values())}')
for i, (g, d) in enumerate(plan, 1):
    have |= d if isinstance(d, set) else {g}
    fit = [m for m, n in need.items() if n <= have]
    print(f'tier {i} + {g:14s}: {len(fit):4d}  (specs/ {sum(m.startswith("specs_") for m in fit)})')
    rows.append((g, fit))
print('not covered:', [m for m, n in need.items() if not n <= have])
# collections greedy, on top of tier 3
base = set().union(*[d if isinstance(d, set) else {g} for g, d in plan[:3]])
rest = ['mapof', 'maps', 'subsets', 'unionall', 'slice']; h = set(base); seq = []
while rest:
    g = max(rest, key=lambda g: sum(n <= h | {g} for n in need.values())); h.add(g); rest.remove(g)
    seq.append(f'{g} {sum(n <= h for n in need.values())}')
print('collections greedy:', ' -> '.join(seq))
# properties of the tier-4 set (before enabled)
t4 = rows[3][1]
def pf(ms, label):
    print(f'{label}: {len(ms)} models')
    for k in ['constraints', 'step_constraints', 'step_properties', 'terminal', 'symmetry', 'view', 'prop', 'fair', 'sfair', 'ctl', 'past', 'prob']:
        n = sum(k in MF[m] for m in ms)
        if n: print(f'   {k:16s} {n}')
    print('   refinement       ', sum('refines' in A[m] for m in ms))
    print('   bit vectors      ', sum('bv' in A[m] for m in ms))
    plain = [m for m in ms if not set(MF[m]) & {'prop', 'fair', 'constraints', 'step_constraints', 'step_properties', 'terminal', 'symmetry', 'view'} and 'refines' not in A[m]]
    print('   invariants/deadlock/assumptions only:', len(plain))
    print('   no CTL/past/prob:', sum(not set(MF[m]) & {'ctl', 'past', 'prob'} for m in ms))
pf(t4, 'tier 4 (through collections)')
pf(rows[5][1], 'tier 6 (through recursion)')
print('fits tier 4 but not yet checkable: bit vectors', sum('bv' in A[m] for m in t4), '; refinement (needs S7)', sum('refines' in A[m] for m in t4))
