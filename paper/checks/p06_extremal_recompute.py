"""Check p06: independent pure-Python recomputation of the extremal numbers for n = 6, 10, 14, 18, 22
(Section 7 of main.tex).  No SAT solver and no code from verify/ is used.

Set-up (proved in Section 2 of main.tex): by AFH Theorem 1 and Lemmas 3, 4 and Lemma 2.5, a non-NP
Hamiltonian graph of order n = 4k+2 is C_n + S with S a set of "good" chords (forward length = 1 mod 4).
Let Omega = {S : gamma_t(C_n + S) > n/2}.  By Lemma 2.8, S is in Omega iff no k vertices of one parity
class are adjacent to all vertices of the other class.
  * Every S in Omega is non-NP (Lemma 2.6), so this needs no labelling.
  * Omega is closed under removing chords.  A DFS that adds chords in increasing index order visits all
    of Omega; every set T outside Omega that it meets gets an explicit labelling, verified against the
    definition (from a pool of earlier labellings, or found by local search).  Every chord set outside
    Omega contains such a T (take its longest initial segment inside Omega plus the next chord), so by
    Lemma 2.5 every chord set outside Omega is NP.
Hence, for these n:  non-NP  <=>  S in Omega, and max |E| = n + max |S| over Omega.
"""
import time
from npl_lib import *

out = Tee(__file__)
NS = [int(x) for x in sys.argv[1:]] or [6, 10, 14, 18, 22]


def run(n, seed=12345):
    t0 = time.time()
    k = (n - 2) // 4
    ch = good_chords(n)
    N = len(ch)
    cid = {}
    for i, (a, b) in enumerate(ch):
        cid[a, b] = cid[b, a] = i
    # rows: (X a k-subset of one class) -> for each vertex u of the other class not adjacent to X along the
    # cycle, the mask of chords joining u to X.  X dominates the other class in C_n + S iff S meets every mask.
    rows = []
    for par in (0, 1):
        P = [v for v in range(n) if v % 2 == par]
        Q = [v for v in range(n) if v % 2 != par]
        for X in itertools.combinations(P, k):
            cyc = {(x + 1) % n for x in X} | {(x - 1) % n for x in X}
            masks = []
            for u in Q:
                if u in cyc:
                    continue
                m = 0
                for x in X:
                    if (u, x) in cid:
                        m |= 1 << cid[u, x]
                masks.append(m)
            if all(masks):
                rows.append(masks)
    by_chord = [[r for r in rows if any(m >> c & 1 for m in r)] for c in range(N)]

    def in_omega_after_adding(smask, c):
        t = smask | (1 << c)
        return not any(all(t & m for m in r) for r in by_chord[c])

    assert not any(all(0 & m for m in r) for r in rows)   # C_n itself is in Omega
    rng = random.Random(seed)
    pool = []          # list of (failing cycle vertices with their cycle gcd, labelling)

    def pool_covers(T):
        extra = {}
        for i in T:
            a, b = ch[i]
            extra.setdefault(a, []).append(b); extra.setdefault(b, []).append(a)
        for fails, lab in pool:
            if all(reduce(math.gcd, (lab[w] for w in extra.get(v, ())), g) == 1 for v, g in fails):
                return lab
        return None

    counts = [0] * (N + 1)
    best, tests, searched = [], 0, 0
    stack = [()]
    while stack:
        S = stack.pop()
        counts[len(S)] += 1
        if not best or len(S) > len(best[0]):
            best = [S]
        elif len(S) == len(best[0]):
            best.append(S)
        sm = sum(1 << c for c in S)
        for c in range((S[-1] + 1) if S else 0, N):
            tests += 1
            T = S + (c,)
            if in_omega_after_adding(sm, c):
                stack.append(T)
                continue
            lab = pool_covers(T)
            adj = cycle_adj(n, [ch[i] for i in T])
            if lab is None:
                lab = find_npl_local(adj, rng)
                searched += 1
                assert lab is not None, f"no NPL found for {[ch[i] for i in T]}"
                fails = [(v, math.gcd(lab[(v - 1) % n], lab[(v + 1) % n])) for v in range(n)]
                pool.append(([(v, g) for v, g in fails if g != 1], lab))
            assert is_npl(adj, lab)
    mx = len(best[0])

    def canon(S):
        forms = []
        for s in range(n):
            for refl in (False, True):
                f = (lambda v: (s - v) % n) if refl else (lambda v: (v + s) % n)
                forms.append(tuple(sorted(tuple(sorted((f(a), f(b)))) for a, b in (ch[i] for i in S))))
        return min(forms)
    classes = sorted(set(canon(S) for S in best))
    A, B = Gk_chords(k)
    gk = canon([cid[a, b] for a, b in A + B]) if k >= 2 else ()
    dt = time.time() - t0
    out(f"  n={n} k={k}: good chords={N}, rows={len(rows)}, |Omega| by size={[c for c in counts if c]}, "
        f"|Omega|={sum(counts)}, extension tests={tests}, local searches={searched}, labellings in pool={len(pool)}  [{dt:.1f}s]")
    out(f"     max chords={mx}, max edges={n+mx}, formula n+(n^2-36)/32={n+(n*n-36)//32}, maximum sets: {len(best)} labelled, "
        f"{len(classes)} up to rotation/reflection, G_k among them: {gk in classes}")
    for c in classes:
        out("      ", list(c))
    return dict(N=N, total=sum(counts), mx=mx, nbest=len(best), ncls=len(classes), gk=gk in classes, tests=tests,
                rows=len(rows))


out("== p06: pure-Python recomputation (parity certificates for non-NP, verified labellings for NP)")
expect = {6: (0, 1, 0, 1, 1), 10: (5, 11, 2, 5, 1), 14: (14, 281, 5, 14, 1), 18: (27, 12523, 9, 36, 2),
          22: (44, 922945, 14, 88, 3)}
for n in NS:
    r = run(n)
    if n in expect:
        e = expect[n]
        out.check((r['N'], r['total'], r['mx'], r['nbest'], r['ncls']) == e and r['gk'] and r['mx'] == (n * n - 36) // 32,
                  f"n={n}: (candidate chords, non-NP sets, max chords, max sets labelled, up to symmetry) = {e}; G_k optimal")
out.close()
