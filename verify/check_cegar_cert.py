# Independent sanity checks of the CEGAR / MaxSAT results (check_extremal_cegar.py):
#  (a) sample random chord sets S outside Omega (some k-set of one colour class dominates the other)
#      and confirm, with the plain definition-level checker, that one of the saved labellings is an
#      NPL of C_n + S;
#  (b) re-solve "exists S in Omega with |S| >= opt+1" as a plain SAT problem with a different SAT
#      solver (Glucose 4) and a totalizer cardinality constraint: expect UNSAT; and |S| >= opt: SAT.
import sys, json, random, time
from npl_core import *
from domination import DomTable
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

n = int(sys.argv[1]); samples = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
k = (n - 2) // 4
opt = (k - 1) * (k + 2) // 2
ch = good_chords(n); N = len(ch)
dom = DomTable(n, ch)
labs = json.load(open(f"cegar_labs_{n}.json"))["labellings"]
rng = random.Random(12345)
t0 = time.time()
fails = 0
for s in range(samples):
    X, U, opts = dom.rows[rng.randrange(len(dom.rows))]
    S = set()
    for m in opts:
        S.add(rng.choice([i for i in range(N) if m >> i & 1]))
    for _ in range(rng.randrange(0, 4)):
        S.add(rng.randrange(N))
    assert not dom.exceeds_half(sum(1 << i for i in S))
    adj = cycle_adj(n, [ch[i] for i in S])
    if not any(verify_labeling(adj, L) for L in labs):
        fails += 1
print(f"n={n}: (a) {samples} random sets outside Omega, not certified by a saved labelling: {fails} "
      f"[{time.time()-t0:.1f}s]", flush=True)
for target, expect in ((opt + 1, False), (opt, True)):
    t1 = time.time()
    top = N
    cl = []
    for X, U, opts in dom.rows:
        es = []
        for m in opts:
            top += 1; es.append(top)
            cl += [[-top, -(i + 1)] for i in range(N) if m >> i & 1]
        cl.append(es)
    enc = CardEnc.atleast(lits=list(range(1, N + 1)), bound=target, top_id=top, encoding=EncType.totalizer)
    cl += enc.clauses
    with Solver(name='glucose4', bootstrap_with=cl) as s:
        r = s.solve()
    print(f"   (b) exists S with gamma_t>n/2 and |S| >= {target}: {r} (expected {expect}) [{time.time()-t1:.1f}s]",
          flush=True)
