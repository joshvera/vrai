"""Second stage of the ewd998 VC port: a proof-skeleton search such as a generator would run.
Each VC's invariant disjunction is split by the token position (4 cases) and the old disjunct (4),
and each leaf is a lemma of its own, proved by `grind linear` under one of the four injections.
Round r tries injection r on every leaf not yet proved. Writes antt/src/Ewd.antt (the final file).
Usage: python3 -I leaves.py ANTT_BIN PROJECT_DIR"""
import json, os, re, subprocess, sys, time
antt, proj = sys.argv[1], os.path.abspath(sys.argv[2])
tmpl = open(os.path.join(proj, 'src', 'Ewd.tmpl')).read()
names = re.findall(r'TACTIC_(\w+)', tmpl)
hyps = {}
for m in re.finditer(r'pub vc_(\w+) : \(x : St\) → C x → I x → (.*) → Good \(s_\1 x\)', tmpl):
    hyps[m.group(1)] = m.group(2).split(' → ')
G = 'grind linear steps 12800000'
O = 'omega linear'
UNF = 'unfolding C I posOk typeOk inv invA invB invC qb Near Good computes'
POS = ['𝟘', '𝟙', 'z2', 'z3']
OLD = ['invA x', 'invB x', 'invC x', 'x.tc ≡ true']
INJ = [lambda t: f'inl ({t})', lambda t: f'inr (inl ({t}))', lambda t: f'inr (inr (inl ({t})))', lambda t: f'inr (inr (inr ({t})))']
head = tmpl[:tmpl.index('abbrev s_probe')]
head = head.replace('from native.Int use ℤ,', 'from native.Int use computes, ℤ_discrete, ℤ,')
head += '''pub pos4 : (x : St) → posOk x → (x.pos ≡ 𝟘) ⊎ ((x.pos ≡ 𝟙) ⊎ ((x.pos ≡ z2) ⊎ (x.pos ≡ z3)))
unfolding posOk
pos4 x h = elim (ℤ_discrete x.pos 𝟘) [ yes e ↦ inl e | no n0 ↦ elim (ℤ_discrete x.pos 𝟙) [
    yes e ↦ inr (inl e) | no n1 ↦ elim (ℤ_discrete x.pos z2) [ yes e ↦ inr (inr (inl e)) | no n2 ↦ inr (inr (inr (omega linear))) ] ] ]

'''
body = tmpl[tmpl.index('abbrev s_probe'):]
abbrevs = ''.join(re.findall(r'(abbrev s_\w+ : St → St\ns_\w+ x = record x \{[^}]*\}\n)', body))
choice = {}  # (vc, p, d) -> injection index
def leaf_name(n, p, d): return f'leaf_{n}_{p}_{d}'
def write(round_):
    out = [head, abbrevs]
    for n in names:
        hs = ' → '.join(hyps[n]); args = ' '.join(f'h{k}' for k in range(len(hyps[n])))
        for p in range(4):
            for d in range(4):
                k = choice.get((n, p, d), round_)
                out.append(f'leaf_{n}_{p}_{d} : (x : St) → C x → I x → {hs} → x.pos ≡ {POS[p]} → {OLD[d]} →\n'
                           f'  invA (s_{n} x) ⊎ (invB (s_{n} x) ⊎ (invC (s_{n} x) ⊎ ((s_{n} x).tc ≡ true)))\n{UNF}\n'
                           f'leaf_{n}_{p}_{d} x hC hI {args} e o = {INJ[k](G)}\n')
        def D(p): return (f'elim hI.2.1 [ inl a ↦ L{p}0 a | inr b ↦ elim b [ inl bb ↦ L{p}1 bb | inr c ↦ elim c [ '
                          f'inl cc ↦ L{p}2 cc | inr tc1 ↦ L{p}3 tc1 ] ] ]')
        P = (f'elim (pos4 x hI.0) [ inl e ↦ {D(0)} | inr e1 ↦ elim e1 [ inl e ↦ {D(1)} | inr e2 ↦ elim e2 [ '
             f'inl e ↦ {D(2)} | inr e ↦ {D(3)} ] ] ]')
        for p in range(4):
            for d in range(4):
                P = P.replace(f'L{p}{d} ', f'leaf_{n}_{p}_{d} x hC hI {args} e ')
        out.append(f'pub vc_{n} : (x : St) → C x → I x → {hs} → Good (s_{n} x)\n{UNF}\n'
                   f'vc_{n} x hC hI {args} = (({O}, {O}, ({O}, {P}), {O}), {O})\n')
    src = '\n'.join(out).replace('from std.Path use', 'from std.Path use', 1)
    open(os.path.join(proj, 'src', 'Ewd.antt'), 'w').write(src)
for r in range(4):
    write(r)
    t0 = time.time()
    rep = json.loads(subprocess.run([antt, 'report', os.path.join(proj, 'src', 'Ewd.antt')], capture_output=True, text=True, cwd=proj).stdout)
    st = {d['name']: d['status'] for d in rep['declarations']}
    new = 0
    for n in names:
        for p in range(4):
            for d in range(4):
                if (n, p, d) not in choice and st.get(leaf_name(n, p, d)) == 'admitted':
                    choice[(n, p, d)] = r; new += 1
    vcs = sum(st.get(f'vc_{n}') == 'admitted' for n in names)
    print(f'round {r}: {new} leaves newly proved, {len(choice)} of {16*len(names)} in all; VCs admitted {vcs} of {len(names)}; {time.time()-t0:.0f} s', flush=True)
write(0)
json.dump({f'{a}_{b}_{c}': v for (a, b, c), v in choice.items()}, open(os.path.join(proj, 'choice.json'), 'w'))
