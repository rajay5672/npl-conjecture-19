# Verify the reductions used to restrict the extremal search:
#  (R1) C_n is NP for n != 2 mod 4 (so every Hamiltonian graph with n != 2 mod 4 is NP, since adding
#       edges between vertices of degree >= 2 preserves NP), via the paper's explicit labelling;
#       C_n is not NP for n = 2 mod 4 (gamma_t(C_n) = n/2 + 1 > n/2, and SAT).
#  (R2) For n = 2 mod 4, C_n + one chord {0,d} is NP whenever d != 1 (mod 4)  (d = 2..n-2).
#       By rotation every chord {i,i+d} is covered; by monotonicity any Hamiltonian graph with such
#       a chord (w.r.t. some Hamilton cycle) is NP.  Hence non-NP Hamiltonian graphs are C_n plus
#       chords of forward difference = 1 (mod 4) only.
import sys
from npl_core import *


def paper_cycle_label(n):
    # f(v_i) = floor(n/2) + (i+1)/2 for odd i, i/2 for even i  (vertices v_1..v_n -> index i-1)
    return [(n // 2 + (i + 1) // 2) if i % 2 else i // 2 for i in range(1, n + 1)]


NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
bad = []
for n in range(3, NMAX + 1):
    adj = cycle_adj(n)
    if n % 4 != 2:
        ok = verify_labeling(adj, paper_cycle_label(n))
        if not ok:
            bad.append(("R1", n))
    else:
        gt = gamma_t_bipartite(adj)
        if not (gt == n // 2 + 1):
            bad.append(("R1-gt", n, gt))
        if n <= 30 and sat_npl(adj) is not None:
            bad.append(("R1-sat", n))
print("R1 (cycles) checked n=3..%d; failures: %s" % (NMAX, bad), flush=True)

bad2 = []
for n in range(6, 31, 4):
    for d in range(2, n - 1):
        if d % 4 == 1:
            continue
        lab = sat_npl(cycle_adj(n, [(0, d)]))
        if lab is None:
            bad2.append((n, d))
    # and the good differences: a single good chord leaves the graph non-NP?
    goodres = []
    for d in range(5, n - 4, 4):
        goodres.append((d, sat_npl(cycle_adj(n, [(0, d)])) is not None))
    print(f"R2 n={n}: every single chord with d != 1 mod 4 gives NP: {not [b for b in bad2 if b[0]==n]}; "
          f"single good chords (d, NP?): {goodres}", flush=True)
print("R2 failures:", bad2)
