# Second, independent route to the extremal number (scales further than the DFS):
#  Omega := { S good-chord set : gamma_t(C_n+S) > n/2 }.  Omega-sets are non-NP (odd labels must
#  totally dominate).  Every S outside Omega contains a member of the finite family F, where for a
#  k-set X of one colour class that could dominate the other class, F_X = sets choosing for each
#  vertex u not covered by X along the cycle one chord u-x, x in X.  If every member of F is NP
#  (checked by SAT, labelling verified), then non-NP == Omega, and max|non-NP S| = max|Omega|,
#  which we compute exactly with MaxSAT (RC2).
import sys, time, itertools
from npl_core import *
from domination import DomTable
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

for n in map(int, sys.argv[1:]):
    t0 = time.time()
    k = (n - 2) // 4
    ch = good_chords(n); N = len(ch)
    cs = ChordSpace(n, ch)
    dom = DomTable(n, ch)
    # ---- F members, canonicalised
    Fcanon = set()
    for X, U, opts in dom.rows:
        lists = [[i for i in range(N) if m >> i & 1] for m in opts]
        for choice in itertools.product(*lists):
            Fcanon.add(cs.canon(sum(1 << i for i in choice)))
    t1 = time.time()
    solver = CycleChordNP(n, ch)
    nonNP_in_F = []
    for M in sorted(Fcanon, key=lambda m: bin(m).count('1')):
        S = [i for i in range(N) if M >> i & 1]
        if solver.solve(S) is None:
            nonNP_in_F.append(S)
    t2 = time.time()
    # ---- MaxSAT: maximise |S| subject to S in Omega
    w = WCNF()
    y = list(range(1, N + 1)); top = N
    for X, U, opts in dom.rows:
        es = []
        for m in opts:
            top += 1; es.append(top)
            for i in range(N):
                if m >> i & 1:
                    w.append([-top, -y[i]])
        w.append(es)
    for i in range(N):
        w.append([y[i]], weight=1)
    with RC2(w) as rc2:
        model = rc2.compute()
        cost = rc2.cost
        Sopt = [i for i in range(N) if model[i] > 0]
        # enumerate optimal chord sets (labelled), blocking on the y variables only, up to a cap
        sols = [frozenset(Sopt)]
        cap = 300
        while len(sols) < cap:
            last = sols[-1]
            rc2.add_clause([-y[i] if i in last else y[i] for i in range(N)])
            mdl = rc2.compute()
            if mdl is None or rc2.cost != cost:
                break
            sols.append(frozenset(i for i in range(N) if mdl[i] > 0))
    opt = N - cost
    sols = set(sols)
    canon_opt = set(cs.canon(sum(1 << i for i in s)) for s in sols)
    adj = cycle_adj(n, [ch[i] for i in Sopt])
    gt = gamma_t_bipartite(adj)
    sat = sat_npl(adj)
    gk = cs.canon(sum(1 << cs.idx[frozenset(c)] for c in Gk_chords(k)))
    print(f"n={n} k={k}: good chords={N}; dominator rows={len(dom.rows)}; |F| up to symmetry={len(Fcanon)} "
          f"(sizes {sorted(set(bin(m).count('1') for m in Fcanon))}); F members that are NOT NP: {len(nonNP_in_F)} "
          f"[F {t1-t0:.1f}s, SAT {t2-t1:.1f}s]")
    print(f"   max |Omega set| = {opt} -> max edges non-NP Hamiltonian = {n+opt}; "
          f"formula n+(n^2-36)/32 = {n+(n*n-36)//32}; witness gamma_t={gt} (n/2={n//2}), witness SAT-NP={sat is not None}")
    print(f"   optimal sets enumerated (labelled, cap {cap}) = {len(sols)}; up to symmetry = {len(canon_opt)}; "
          f"G_k among them: {gk in canon_opt}  [total {time.time()-t0:.1f}s]", flush=True)
    if nonNP_in_F:
        print("   !! non-NP F members (first 5):", [[ch[i] for i in S] for S in nonNP_in_F[:5]])
