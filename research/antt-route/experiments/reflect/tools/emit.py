"""Emits the k-copy mutex instance as AnTT text over the translation of Cover.lean (the names that
mathlib/tools/translate gives), as a host would: Lean never sees the instance.
Usage: python3 -I emit.py K MODULE OUT.antt [broken]"""
import sys
k, mod, out = int(sys.argv[1]), sys.argv[2], sys.argv[3]
broken = len(sys.argv) > 4
d = 3 * k
def e(*pairs):
    v = [0] * d
    for i, n in pairs: v[i] += n
    return v
idle = lambda j: 3 * j; lock = lambda j: 3 * j + 1; crit = lambda j: 3 * j + 2
c = [1 if i % 3 == 1 else 0 for i in range(d)]
m = [i % 3 == 0 for i in range(d)]
ts = []
for j in range(k):
    ts += [(e((idle(j), 1), (lock(j), 1)), e((crit(j), 1))), (e((crit(j), 1)), e((idle(j), 1), (lock(j), 1)))]
bad = [e((crit(j), 2)) for j in range(k)]
B = []
for j in range(k):
    B += [e((crit(j), 2)), e((idle(j), 1), (lock(j), 1), (crit(j), 1))]
    if not (broken and j == k - 1): B.append(e((idle(j), 2), (lock(j), 2)))
def lst(xs, f):
    s = 'List-nil-con'
    for x in reversed(xs): s = f'(List-cons-con {f(x)} {s})'
    return s
nat = lambda v: lst(v, str)
txt = f'''from ml.Base.Data use Bool, false, true, ℕ
from ml.Base.Classes use Membership-mem
from ml.Cover use Cover-Net, Cover-le, Net-mk, Reach, Tr-mk, check, check-sound
from ml.Init.Data.List.Basic use List-inst_membership
from ml.Init.Prelude use List, List-cons-con, List-nil-con
from std.Path use ◌≡◌, refl
-- {k} copies of a lock-protected critical section, {d} places, every N; emitted, not translated.
net : Cover-Net
net = Net-mk {nat(c)} {lst(m, lambda b: 'true' if b else 'false')}
  {lst(ts, lambda t: f'(Tr-mk {nat(t[0])} {nat(t[1])})')}
bad : List {{0}} (List {{0}} ℕ)
bad = {lst(bad, nat)}
cert : List {{0}} (List {{0}} ℕ)
cert = {lst(B, nat)}
ok : check net bad cert ≡ {'false' if broken else 'true'}
unfolding net bad cert
ok = refl
'''
if not broken:
    txt += '''safe : (n : ℕ) (s : List {0} ℕ) → Reach net n s → (x : List {0} ℕ) →
  Membership-mem {0, 0} ⦃i = List-inst_membership {0}⦄ bad x → Cover-le x s ≡ false
safe n s h x a = check-sound net bad cert ok n s h x a
'''
open(out, 'w').write(txt)
