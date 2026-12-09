"""Model-level features per model from the IR dumps. Usage: python3 -I modelfeat.py IR_DIR OUT_JSON"""
import json, os, sys, collections
def kinds(t, acc):
    if isinstance(t, dict):
        for k, v in t.items(): acc.add(k); kinds(v, acc)
    elif isinstance(t, list):
        for x in t: kinds(x, acc)
M = {}
for fn in os.listdir(sys.argv[1]):
    p = json.load(open(os.path.join(sys.argv[1], fn))); m = p['model']; f = set()
    for pr in m.get('properties', []):
        acc = set(); kinds(pr['formula'], acc); f.add('prop')
        if 'Branch' in acc: f.add('ctl')
        if 'Past' in acc: f.add('past')
        if 'Probability' in acc: f.add('prob')
    if m.get('fairness'): f.add('fair')
    if any(x['strong'] for x in m.get('fairness', [])): f.add('sfair')
    for k in ['constraints', 'step_constraints', 'step_properties', 'symmetry', 'hidden', 'inductive']:
        if m.get(k): f.add(k)
    for k in ['view', 'terminal', 'log', 'inputs']:
        if m.get(k) is not None: f.add(k)
    if p.get('derived'): f.add('derived')
    M[fn[:-5]] = sorted(f)
json.dump(M, open(sys.argv[2], 'w'))
