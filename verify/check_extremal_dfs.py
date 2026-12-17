# Exact enumeration of ALL non-NP chord sets S (good chords only, by the reductions) on C_n,
# n = 2 mod 4, by DFS over the down-closed family (non-NP is closed under removing chords).
# Every candidate is classified exactly by SAT (NP answers come with a verified labelling).
# Reports: max |S| (so max edges = n + max|S|), level counts, and the test
# "non-NP  <=>  gamma_t > n/2" on every enumerated set (NP => gamma_t <= n/2 holds trivially).
import sys, time
from npl_core import *
from domination import DomTable

n = int(sys.argv[1]); k = (n - 2) // 4
ch = good_chords(n); N = len(ch)
solver = CycleChordNP(n, ch)
dom = DomTable(n, ch)
t0 = time.time()
counts = [0] * (N + 1)
sat_calls = 0
best = []
iff_fail = []
# cross-check gamma_t > n/2 with the slow generic routine on a sample
stack = [()]
assert solver.solve([]) is None
while stack:
    S = stack.pop()
    counts[len(S)] += 1
    m = sum(1 << c for c in S)
    if not dom.exceeds_half(m):
        iff_fail.append(S)
    if counts[len(S)] <= 3:
        assert (gamma_t_bipartite(cycle_adj(n, [ch[c] for c in S])) > n // 2) == dom.exceeds_half(m)
    if len(S) > (len(best[0]) if best else -1):
        best = [S]
    elif len(S) == len(best[0]):
        best.append(S)
    start = S[-1] + 1 if S else 0
    for c in range(start, N):
        T = S + (c,)
        sat_calls += 1
        if solver.solve(T) is None:
            stack.append(T)
mx = len(best[0])
print(f"n={n} k={k} good chords={N} nonNP sets per size={[c for c in counts if c]} total={sum(counts)} "
      f"SAT calls={sat_calls} time={time.time()-t0:.1f}s")
print(f"  max chords in a non-NP set = {mx}  -> max edges of non-NP Hamiltonian graph = {n+mx};"
      f" formula n+(n^2-36)/32 = {n + (n*n-36)//32}; number of maximum sets (labelled) = {len(best)}")
cs = ChordSpace(n, ch)
canon_best = sorted(set(cs.canon(sum(1 << c for c in S)) for S in best))
print(f"  maximum sets up to rotation/reflection: {len(canon_best)}")
for cm in canon_best[:5]:
    print("   ", cs.to_chords(cm))
gk = cs.canon(sum(1 << cs.idx[frozenset(c)] for c in Gk_chords(k)))
print(f"  G_k is among the maximum sets: {gk in canon_best}")
print(f"  non-NP sets with gamma_t <= n/2 (counterexamples to the iff): {len(iff_fail)}")
