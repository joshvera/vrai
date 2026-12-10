"""Allowlist census: map every spock_ir construct a model uses to how TT+ covers it.
Usage: python3 -I allow.py IR_DIR OUT_JSON
Each construct is mapped to one of: 'tt' (Typed TLA today), 'elab' (an elab clause only),
a native group name (a TT+ addition), or 'reject:<why>'. Unmapped constructs are reported."""
import json, os, sys, collections

def tag(x):
    if isinstance(x, str): return x, None
    if isinstance(x, dict) and len(x) == 1: return next(iter(x.items()))
    return None, None

class Model:
    def __init__(s, p):
        s.p = p; s.need = collections.Counter(); s.unmapped = collections.Counter(); s.fn_ctx = None
    def tyk(s, t):
        k, v = tag(s.p['tys'][t])
        if k == 'Def':
            d = s.p['types'][v]; dk, dv = tag(d['kind'])
            return 'Def:' + (dk or '?'), dv
        return k, v
    def add(s, cat, what):
        s.need[(cat, what)] += 1
    def domain(s, d):
        k, v = tag(d)
        if k == 'Set': s.expr(v); s.add('tt', 'Domain::Set'); return
        tk, tv = s.tyk(v)
        if tk in ('Bool', 'Range', 'Def:Atoms'): s.add('elab', 'Domain::' + tk)
        elif tk == 'Def:Variant' or tk == 'Def:Enum':
            # payload-free constructors enumerate as a literal; payloads need a product
            ctors = s.p['types'][s.p['tys'][v]['Def']]['kind'][tk[4:]]
            if any(c.get('fields') for c in ctors): s.add('unionall', 'Domain::Variant(payload)'); s.add('record', 'Domain::Variant')
            else: s.add('record', 'Domain::Variant')
        elif tk == 'Def:Struct': s.add('record', 'Domain::Struct'); s.add('unionall', 'Domain::Struct')
        elif tk == 'Tuple': s.add('record', 'Domain::Tuple'); s.add('unionall', 'Domain::Tuple')
        elif tk == 'Set': s.add('subsets', 'Domain::Set<T>')
        elif tk == 'Map': s.add('maps', 'Domain::Map'); s.add('subsets', 'Domain::Map'); s.add('unionall', 'Domain::Map')
        elif tk == 'Nat' or tk == 'Int': s.add('reject:infinite', 'Domain::' + tk)
        elif tk == 'BitVec': s.add('elab', 'Domain::BitVec')
        else: s.unmapped['Domain::' + str(tk)] += 1
    def pat(s, pt):
        k, v = tag(pt)
        if k is None: k = pt if isinstance(pt, str) else '?'
        if k in ('Wild', 'Bind', 'Bool', 'Int', 'Atom', 'BitVec'): s.add('elab', 'Pattern::' + k)
        elif k in ('Ctor', 'Tuple'):
            s.add('record', 'Pattern::' + k)
            for q in (v[2] if k == 'Ctor' else v): s.pat(q)
        elif k == 'Or':
            s.add('elab', 'Pattern::Or'); [s.pat(q) for q in v]
        else: s.unmapped['Pattern::' + str(k)] += 1
    def step(s, st):
        k, v = tag(st)
        if k is None and st == 'Stop': k = 'Stop'
        if k == 'Yield': s.add('tt', 'Step::Yield'); s.expr(v)
        elif k == 'Stop': s.add('elab', 'Step::Stop')
        elif k == 'Let': s.add('tt', 'Step::Let'); s.expr(v['value']); s.step(v['then'])
        elif k == 'OneOf': s.add('tt', 'Step::OneOf'); s.domain(v['domain']); s.step(v['then'])
        elif k == 'Any': s.add('tt', 'Step::Any'); [s.step(x) for x in v]
        elif k == 'If': s.add('elab', 'Step::If'); s.expr(v['cond']); s.step(v['then']); s.step(v['otherwise'])
        elif k == 'Match':
            s.add('record', 'Step::Match'); s.expr(v['scrutinee'])
            for a, b in v['arms']: s.pat(a); s.step(b)
        elif k == 'Bind':
            s.add('prog', 'Step::Bind'); [s.expr(a) for a in v['args']]; s.step(v['then'])
        elif k == 'Random': s.add('reject:random', 'Step::Random')
        else: s.unmapped['Step::' + str(k)] += 1
    def expr(s, e):
        k, v = tag(e['kind']); ty = e['ty']
        T = lambda x: s.tyk(x['ty'])[0]
        if k in ('Bool', 'Int', 'Local', 'Atom'): s.add('tt', 'Expr::' + k)
        elif k == 'Const': s.add('prog', 'Expr::Const')
        elif k in ('Field', 'Component'): s.add('record', 'Expr::' + k); s.expr(v[0])
        elif k in ('Struct', 'Tuple'):
            s.add('record', 'Expr::' + k); [s.expr(x) for x in (v[1] if k == 'Struct' else v)]
        elif k == 'Ctor': s.add('record', 'Expr::Ctor'); [s.expr(x) for x in v[2]]
        elif k == 'Index':
            bt = T(v[0])
            if bt in ('Map', 'Seq'): s.add('tt', 'Index::' + bt)
            else: s.unmapped['Index::' + bt] += 1
            s.expr(v[0]); s.expr(v[1])
        elif k == 'Unary':
            s.add('tt' if v[0] == 'Not' else 'elab', 'UnOp::' + v[0]); s.expr(v[1])
            if v[0] == 'Neg': s.add('int64', 'UnOp::Neg')
        elif k == 'Binary':
            op, a, b = v; at = T(a)
            if op in ('And', 'Or', 'Implies', 'Eq'): s.add('tt', 'BinOp::' + op)
            elif op == 'Ne': s.add('elab', 'BinOp::Ne')
            elif op in ('Lt', 'Le', 'Gt', 'Ge'):
                if at in ('Int', 'Nat', 'Range'): s.add('tt' if op in ('Lt', 'Le') else 'elab', 'BinOp::' + op)
                elif at == 'BitVec': s.add('tt', 'BinOp::' + op + '(bv)')
                elif at == 'Set': s.add('elab', 'BinOp::' + op + '(set)')
                else: s.unmapped['BinOp::%s(%s)' % (op, at)] += 1
            elif op in ('Add', 'Sub', 'Mul', 'Div', 'Rem'):
                if at == 'BitVec': s.add('tt', 'BinOp::%s(bv)' % op)
                elif at == 'Set' and op == 'Sub': s.add('tt', 'BinOp::Sub(set)')
                else: s.add('tt', 'BinOp::' + op); s.add('int64', 'BinOp::' + op)
            elif op in ('Union', 'Intersect', 'Diff', 'In'):
                s.add('tt', 'BinOp::%s(%s)' % (op, at if op != 'In' else T(b)))
            elif op == 'Subset': s.add('elab', 'BinOp::Subset')
            elif op == 'Concat': s.add('tt', 'BinOp::Concat')
            elif op in ('Xor', 'Shl', 'Shr', 'BitAnd', 'BitOr'): s.add('tt', 'BinOp::%s(%s)' % (op, at))
            else: s.unmapped['BinOp::' + op] += 1
            s.expr(a); s.expr(b)
        elif k == 'Builtin':
            b, args = v
            bk = b if isinstance(b, str) else 'BitVec'
            at = T(args[0]) if args else None
            M = {'Keys': 'tt', 'HasKey': 'elab', 'Remove': 'mapof', 'RangeSet': 'tt', 'RangeSetExcl': 'elab',
                 'UnionAll': 'unionall', 'Subsets': 'subsets', 'Maps': 'maps', 'Push': 'seqlit',
                 'Head': 'tt', 'Tail': 'tt', 'Slice': 'slice', 'Elements': 'elab', 'Min': 'elab', 'Max': 'elab',
                 'ToNat': 'fail', 'BitVec': 'tt'}
            if bk == 'BitVec' and 'Cast' in json.dumps(b): s.add('bvcast', 'Builtin::BitVec(Cast)')
            elif bk == 'Len': s.add('tt' if at == 'Seq' else 'card', 'Builtin::Len(%s)' % at)
            elif bk in M: s.add(M[bk], 'Builtin::' + bk)
            else: s.unmapped['Builtin::' + bk] += 1
            [s.expr(x) for x in args]
        elif k == 'Call':
            f = s.p['fns'][v[0]]
            s.add('recursion' if f.get('recursive') else 'prog', 'Expr::Call'); [s.expr(x) for x in v[1]]
        elif k == 'If': s.add('tt', 'Expr::If'); [s.expr(v[x]) for x in ('cond', 'then', 'otherwise')]
        elif k == 'Match':
            s.add('record', 'Expr::Match'); s.expr(v['scrutinee'])
            for a, b in v['arms']: s.pat(a); s.expr(b)
        elif k == 'Let': s.add('tt', 'Expr::Let'); s.expr(v['value']); s.expr(v['body'])
        elif k == 'Set': s.add('tt', 'Expr::Set'); [s.expr(x) for x in v]
        elif k == 'Seq':
            s.add('seqlit' if v else 'tt', 'Expr::Seq' + ('' if v else '(empty)')); [s.expr(x) for x in v]
        elif k == 'Map':
            if v: s.add('elab', 'Expr::Map'); s.add('fail', 'Expr::Map(dup key)')
            else: s.add('tt', 'Expr::Map(empty)')
            for a, b in v: s.expr(a); s.expr(b)
        elif k == 'Update':
            bt = T(v['base']); s.expr(v['base'])
            for path, val in v['updates']:
                cur = v['base']['ty']
                for ps in path:
                    pk, pv = tag(ps); ck = s.tyk(cur)[0]
                    if pk in ('Field', 'Component'): s.add('record', 'Path::' + pk)
                    elif pk == 'Index':
                        if ck == 'Map': s.add('tt', 'Path::Index(map)')
                        elif ck == 'Seq': s.add('sequpd', 'Path::Index(seq)')
                        else: s.unmapped['Path::Index(%s)' % ck] += 1
                        s.expr(pv)
                    # descend the type
                    tk, tv = tag(s.p['tys'][cur])
                    try:
                        if tk == 'Def':
                            d = s.p['types'][tv]['kind']
                            if 'Struct' in d: cur = d['Struct'][pv]['ty']
                        elif tk == 'Tuple': cur = tv[pv]
                        elif tk == 'Map': cur = tv[1]
                        elif tk == 'Seq': cur = tv
                    except Exception: pass
                s.expr(val)
        elif k == 'Quant':
            s.add('tt', 'Expr::Quant')
            if len(v['binders']) > 1: s.add('elab', 'Quant(multi)')
            for _, d in v['binders']: s.domain(d)
            s.expr(v['body'])
        elif k == 'Choose': s.add('tt', 'Expr::Choose'); s.domain(v['domain']); s.expr(v['body'])
        elif k == 'SetOf':
            s.add('tt', 'Expr::SetOf')
            if len(v['binders']) > 1: s.add('unionall', 'SetOf(multi)')
            for _, d in v['binders']: s.domain(d)
            s.expr(v['value'])
            if v.get('filter'): s.expr(v['filter'])
        elif k == 'MapOf': s.add('mapof', 'Expr::MapOf'); s.domain(v['domain']); s.expr(v['value'])
        elif k == 'SeqOf': s.add('seqof', 'Expr::SeqOf'); s.generic(v)
        elif k == 'SumOf': s.add('sumof', 'Expr::SumOf'); s.add('int64', 'SumOf'); s.generic(v)
        elif k == 'Enabled':
            s.add('refines' if s.fn_ctx and s.fn_ctx.startswith('refines ') else 'enabled', 'Expr::Enabled')
            [s.expr(x) for x in v[1]]
        elif k == 'BitVec': s.add('tt', 'Expr::BitVec'); s.add('bv', 'Expr::BitVec')
        else: s.unmapped['Expr::' + str(k)] += 1
        if s.tyk(ty)[0] == 'BitVec': s.add('bv', 'Ty::BitVec')
    def generic(s, v):
        if isinstance(v, dict):
            if 'kind' in v and 'ty' in v and 'span' in v: s.expr(v); return
            if len(v) == 1:
                k, _ = tag(v)
                if k in ('Set', 'Type') and isinstance(v[k], (dict, int)) and not isinstance(v[k], bool):
                    s.domain(v); return
            for x in v.values(): s.generic(x)
        elif isinstance(v, list):
            for x in v: s.generic(x)

def run(path):
    p = json.load(open(path)); m = Model(p)
    for a in p['actions']:
        m.fn_ctx = a['name']; m.step(a['body'])
    for f in p['fns']:
        m.fn_ctx = f['name']; m.expr(f['body'])
    m.fn_ctx = None
    for c in p['consts']: m.generic(c)
    for t in p['tys']:
        if tag(t)[0] == 'Nat': m.add('fail', 'Ty::Nat')
    md = p['model']
    m.fn_ctx = 'model'
    for k in ('properties', 'fairness'): m.generic(md.get(k))
    for pr in md.get('properties', []):
        if pr['name'].startswith('refines '): m.add('refines', 'refinement')
    for i in md.get('step_properties', []):
        if p['fns'][i]['name'].startswith('refines '): m.add('refines', 'refinement')
    return m

if __name__ == '__main__':
    out = {}; unm = collections.Counter(); kinds = collections.defaultdict(set)
    for fn in sorted(os.listdir(sys.argv[1])):
        m = run(os.path.join(sys.argv[1], fn))
        name = fn[:-5]
        out[name] = sorted({c for (c, w) in m.need})
        for (c, w) in m.need: kinds[c].add(w)
        for u, n in m.unmapped.items(): unm[u] += 1
    json.dump(out, open(sys.argv[2], 'w'), indent=0)
    print('unmapped constructs (models):', dict(unm) or 'none')
    for c in sorted(kinds): print(f'{c:16s}', ', '.join(sorted(kinds[c])))
