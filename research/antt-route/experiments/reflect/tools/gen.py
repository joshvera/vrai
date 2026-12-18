"""Writes the k-copy mutex net, its bad markings and its certificate, as Lean and AnTT instance files.
Usage: python3 -I gen.py K LEAN_OUT ANTT_OUT [broken]"""
import sys
k = int(sys.argv[1]); d = 3 * k
broken = len(sys.argv) > 4
def e(*pairs):
    v = [0] * d
    for i, n in pairs: v[i] += n
    return v
idle = lambda j: 3 * j; lock = lambda j: 3 * j + 1; crit = lambda j: 3 * j + 2
c = [1 if i % 3 == 1 else 0 for i in range(d)]
m = [i % 3 == 0 for i in range(d)]
ts = []
for j in range(k):
    ts.append((e((idle(j), 1), (lock(j), 1)), e((crit(j), 1))))
    ts.append((e((crit(j), 1)), e((idle(j), 1), (lock(j), 1))))
bad = [e((crit(j), 2)) for j in range(k)]
B = []
for j in range(k):
    B += [e((crit(j), 2)), e((idle(j), 1), (lock(j), 1), (crit(j), 1))]
    if not (broken and j == k - 1): B.append(e((idle(j), 2), (lock(j), 2)))
L = lambda v: '[' + ', '.join(map(str, v)) + ']'
LB = lambda v: '[' + ', '.join('true' if x else 'false' for x in v) + ']'
lean = f'''import Cover
open Cover
-- {k} copies of a lock-protected critical section, {d} places; every N processes per copy.
def net : Net := Net.mk {L(c)} {LB(m)}
  [{', '.join(f'Tr.mk {L(p)} {L(q)}' for p, q in ts)}]
def bad : List Vec := [{', '.join(map(L, bad))}]
def B : List Vec := [{', '.join(map(L, B))}]
theorem ok : check net bad B = {'false' if broken else 'true'} := by decide +kernel
'''
if not broken:
    lean += 'theorem safe (n : Nat) (s : Vec) (h : Reach net n s) : ∀ x ∈ bad, le x s = false :=\n  check_sound ok n s h\n'
open(sys.argv[2], 'w').write(lean)
A = lambda v: '[ ' + ', '.join(map(str, v)) + ' ]' if v else '[]'
AB = lambda v: '[ ' + ', '.join('true' if x else 'false' for x in v) + ' ]'
antt = f'''from Prim.Native.Nat use ℕ
from std.Bool use Bool, true, false
from std.List use List, [], ◌∷◌
from std.Path use ◌≡◌, refl
from cover.Cover use Mem, Net, Tr, Vec, all, any, check, check_sound, closed, covers, eqn, initc, le, leOff, len, Reach, vadd, vsub, wf
-- {k} copies of a lock-protected critical section, {d} places; every N processes per copy.
net : Net
net = record {{ c = {A(c)}; m = {AB(m)};
  ts = [ {', '.join(f'record {{ pre = {A(p)}; post = {A(q)} }}' for p, q in ts)} ] }}
bad : List Vec
bad = [ {', '.join(map(A, bad))} ]
cert : List Vec
cert = [ {', '.join(map(A, B))} ]
ok : check net bad cert ≡ {'false' if broken else 'true'}
unfolding net bad cert check wf closed initc covers le vadd vsub leOff len eqn all any
ok = refl
'''
if not broken:
    antt += 'safe : (n : ℕ) (s : Vec) → Reach net n s → (x : Vec) → Mem x bad → le x s ≡ false\nsafe n s h = check_sound net bad cert ok n s h\n'
open(sys.argv[3], 'w').write(antt)
