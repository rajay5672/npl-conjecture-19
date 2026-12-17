# Parallel version of check_extremal_dfs.py (same exact method): the DFS over the down-closed
# family of non-NP good-chord sets is split by the two smallest chord indices.
import sys, time
from multiprocessing import Pool
from npl_core import *
from domination import DomTable

G = {}


def init(n):
    ch = good_chords(n)
    G['n'], G['ch'] = n, ch
    G['solver'] = CycleChordNP(n, ch)
    G['dom'] = DomTable(n, ch)


def subtree(root):
    n, ch, solver, dom = G['n'], G['ch'], G['solver'], G['dom']
    N = len(ch)
    counts = [0] * (N + 1); best = []; iff_fail = 0; calls = 1
    if solver.solve(root) is not None:
        return counts, best, iff_fail, calls
    stack = [tuple(root)]
    while stack:
        S = stack.pop()
        counts[len(S)] += 1
        if not dom.exceeds_half(sum(1 << c for c in S)):
            iff_fail += 1
        if not best or len(S) > len(best[0]):
            best = [S]
        elif len(S) == len(best[0]):
            best.append(S)
        for c in range(S[-1] + 1, N):
            T = S + (c,)
            calls += 1
            if solver.solve(T) is None:
                stack.append(T)
    return counts, best, iff_fail, calls


if __name__ == '__main__':
    n = int(sys.argv[1]); workers = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    k = (n - 2) // 4
    t0 = time.time()
    ch = good_chords(n); N = len(ch)
    init(n)
    assert G['solver'].solve([]) is None  # C_n itself is not NP
    counts = [0] * (N + 1); counts[0] = 1
    best = [()]; iff_fail = 0 if G['dom'].exceeds_half(0) else 1; calls = 0
    singles = []
    for c in range(N):
        calls += 1
        if G['solver'].solve([c]) is None:
            singles.append(c)
            counts[1] += 1
            iff_fail += 0 if G['dom'].exceeds_half(1 << c) else 1
    if singles:
        best = [(c,) for c in singles]
    roots = [(a, b) for a in singles for b in range(a + 1, N)]
    with Pool(workers, initializer=init, initargs=(n,)) as pool:
        for cnt, bst, fl, cl in pool.imap_unordered(subtree, roots, chunksize=4):
            for i in range(N + 1):
                counts[i] += cnt[i]
            iff_fail += fl; calls += cl
            if bst:
                if len(bst[0]) > len(best[0]):
                    best = list(bst)
                elif len(bst[0]) == len(best[0]):
                    best += bst
    mx = len(best[0])
    print(f"n={n} k={k} good chords={N} nonNP sets per size={[c for c in counts if c]} total={sum(counts)} "
          f"SAT calls={calls} time={time.time()-t0:.1f}s ({workers} workers)")
    print(f"  max chords in a non-NP set = {mx}  -> max edges of non-NP Hamiltonian graph = {n+mx};"
          f" formula n+(n^2-36)/32 = {n + (n*n-36)//32}; number of maximum sets (labelled) = {len(best)}")
    cs = ChordSpace(n, ch)
    canon_best = sorted(set(cs.canon(sum(1 << c for c in S)) for S in best))
    print(f"  maximum sets up to rotation/reflection: {len(canon_best)}")
    for cm in canon_best[:5]:
        print("   ", cs.to_chords(cm))
    gk = cs.canon(sum(1 << cs.idx[frozenset(c)] for c in Gk_chords(k)))
    print(f"  G_k is among the maximum sets: {gk in canon_best}")
    print(f"  non-NP sets with gamma_t <= n/2 (counterexamples to the iff): {iff_fail}")
