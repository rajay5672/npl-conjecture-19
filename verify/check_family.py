# Verify the family G_k: definition agreement (Lean mirror vs description), edge count,
# bipartiteness / chord classes, total domination number, and exact non-NP by several methods.
import sys, time, itertools
from npl_core import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for k in range(1, KMAX + 1):
    n = 4 * k + 2
    t0 = time.time()
    ch = Gk_chords(k)
    adj = cycle_adj(n, ch)
    lean = Gk_lean_adj(k)
    same = all(adj[v] == lean[v] for v in range(n))
    E = num_edges(adj)
    formula = n + (k - 1) * (k + 2) // 2
    assert 2 * E == 2 * n + (k - 1) * (k + 2)
    good = set(good_chords(n))
    all_good = all(tuple(sorted(c)) in good for c in ch)
    bip = is_bipartite_parity(adj)
    gt = gamma_t_bipartite(adj)
    line = (f"k={k} n={n} |E|={E} (formula {formula}) leanDefMatches={same} chordsAll1mod4={all_good} "
            f"bipartite={bip} gamma_t={gt} > n/2={n//2}: {gt > n//2}  3|E|>4n: {3*E > 4*n}")
    # brute-force: is there ANY set of n/2 vertices (positions of the odd labels) meeting every N(v)?
    if n <= 22:
        M = masks_of(adj)
        found = False
        for T in itertools.combinations(range(n), n // 2):
            tm = 0
            for t in T:
                tm |= 1 << t
            if all(m & tm for m in M):
                found = True
                break
        line += f"  bruteforce_oddset_TDS_exists={found}"
    if n <= 30:
        lab = sat_npl(adj)
        line += f"  SAT_NP={lab is not None}"
    if n <= 14:
        line += f"  backtrack_NP={exact_npl_bt(adj)}"
    if n <= 14:
        line += f"  gamma_t_general={gamma_t_general(adj)}"
    print(line + f"  [{time.time()-t0:.1f}s]", flush=True)
