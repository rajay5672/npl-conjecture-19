# Scalable version of the Omega argument (see check_extremal_F.py) for larger n:
#  (1) CEGAR: prove that EVERY good-chord set S with gamma_t(C_n+S) <= n/2 is NP.  Keep a list of
#      labellings L_1..L_m; ask a SAT solver for S such that some k-set X of one colour class
#      dominates the other class in C_n+S and no L_j is an NPL of C_n+S.  If UNSAT: done.  Else
#      shrink S greedily (keeping some X dominating), find an NPL of C_n+S by exact SAT and add it
#      (if none exists, S is a counterexample to "non-NP <=> gamma_t > n/2"; it is recorded+blocked).
#  (2) MaxSAT: max |S| with gamma_t(C_n+S) > n/2  (= max |non-NP S| when (1) succeeds).
import sys, time
from npl_core import *
from domination import DomTable
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2, RC2Stratified

n = int(sys.argv[1]); k = (n - 2) // 4
skip_maxsat = len(sys.argv) > 2 and sys.argv[2] == 'nomax'
t0 = time.time()
ch = good_chords(n); N = len(ch)
dom = DomTable(n, ch)
P = [p for p in primes_upto(n) if 2 * p <= n]
at = {v: [] for v in range(n)}  # chords at v: (chord index, other endpoint)
for i, (a, b) in enumerate(ch):
    at[a].append((i, b)); at[b].append((i, a))

y = list(range(1, N + 1)); top = [N]


def new():
    top[0] += 1
    return top[0]


cegar = Solver(name='cadical153')
rsel = []
for X, U, opts in dom.rows:
    r = new(); rsel.append(r)
    for m in opts:
        cegar.add_clause([-r] + [y[i] for i in range(N) if m >> i & 1])
cegar.add_clause(rsel)


def add_labelling(lab):
    """clauses: lab is NOT an NPL of C_n + S."""
    zs = []
    for v in range(n):
        for p in P:
            if lab[(v - 1) % n] % p == 0 and lab[(v + 1) % n] % p == 0:
                z = new(); zs.append(z)
                for i, w in at[v]:
                    if lab[w] % p:
                        cegar.add_clause([-z, -y[i]])
    assert zs, "labelling is an NPL of the bare cycle?!"
    cegar.add_clause(zs)


npsolver = CycleChordNP(n, ch)
labs, bad = [], []
it = 0
while True:
    it += 1
    if not cegar.solve(assumptions=[]):
        break
    mdl = cegar.get_model()
    S = [i for i in range(N) if mdl[i] > 0]
    # greedy shrink while some k-set still dominates (S stays outside Omega)
    for i in list(S):
        T = [j for j in S if j != i]
        if not dom.exceeds_half(sum(1 << j for j in T)):
            S = T
    assert not dom.exceeds_half(sum(1 << j for j in S))
    lab = npsolver.solve(S)
    if lab is None:
        bad.append(S)
        cegar.add_clause([-y[i] for i in S])
    else:
        labs.append(lab)
        add_labelling(lab)
print(f"n={n} k={k}: good chords={N}, dominator rows={len(dom.rows)}; CEGAR iterations={it}, "
      f"labellings used={len(labs)}, non-NP sets with gamma_t<=n/2 found={len(bad)}  [{time.time()-t0:.1f}s]",
      flush=True)
if bad:
    print("   !! counterexamples to iff:", [[ch[i] for i in S] for S in bad[:5]])
import json
json.dump({"n": n, "labellings": labs}, open(f"cegar_labs_{n}.json", "w"))
if skip_maxsat:
    sys.exit(0)
t1 = time.time()
w = WCNF()
tp = N
for X, U, opts in dom.rows:
    es = []
    for m in opts:
        tp += 1; es.append(tp)
        for i in range(N):
            if m >> i & 1:
                w.append([-tp, -y[i]])
    w.append(es)
for i in range(N):
    w.append([y[i]], weight=1)
with RC2(w, solver='cd15') as rc2:
    model = rc2.compute()
    opt = N - rc2.cost
Sopt = [i for i in range(N) if model[i] > 0]
adj = cycle_adj(n, [ch[i] for i in Sopt])
print(f"   MaxSAT: max |S| with gamma_t > n/2 = {opt} -> max edges = {n+opt}; formula n+(n^2-36)/32 = "
      f"{n+(n*n-36)//32}; witness gamma_t={gamma_t_bipartite(adj)} SAT-NP={sat_npl(adj) is not None}  "
      f"[{time.time()-t1:.1f}s]", flush=True)
print("   witness:", [ch[i] for i in Sopt])
