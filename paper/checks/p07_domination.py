"""Check p07: total domination facts used in Sections 2 and 7 of main.tex.

(1) Lemma 2.8: for n = 4k+2 and S a set of good chords, gamma_t(C_n + S) > n/2 iff no k vertices of one
    parity class are adjacent (in C_n + S) to all vertices of the other class.  Compared with a plain
    brute-force test "is there a set of n/2 vertices meeting every neighbourhood" for all S (n = 10) and
    for all S with |S| <= 3 plus 3000 random S (n = 14), and 500 random S (n = 18).
(2) gamma_t(C_n) = floor(n/2) + ceil(n/4) - floor(n/4) for 3 <= n <= 24 (brute force); in particular
    gamma_t(C_n) = n/2 + 1 for n = 2 (mod 4), = n/2 for n = 0 (mod 4), = ceil(n/2) for odd n.
(3) C_5: the labelling (3,1,4,2,5) is an NPL, yet gamma_t(C_5) = 3 > 5/2 (the caveat for odd n).
(4) The coordinates of Remark 7.7: even vertex 2a -> alpha = (k+1)a, odd vertex 2b+1 -> beta = (k+1)b in
    Z/(2k+1).  A pair {2a, 2b+1} is a cycle edge or a good chord iff beta - alpha in {0,...,k}; offsets 0
    and k are exactly the cycle edges; offset t corresponds to forward length 4t+1 from 2a.
    G_k: alpha = 0 is joined to all beta in {0..k}; alpha = k+1+j (0<=j<=k-1) to {0..j} u {alpha};
    alpha in {1..k} to {alpha, alpha+k} only.
"""
from npl_lib import *

out = Tee(__file__)
rng = random.Random(7)


def criterion(n, S):
    """Lemma 2.8 test: True iff gamma_t(C_n + S) > n/2."""
    k = (n - 2) // 4
    adj = cycle_adj(n, S)
    for par in (0, 1):
        P = [v for v in range(n) if v % 2 == par]
        qmask = sum(1 << v for v in range(n) if v % 2 != par)
        for X in itertools.combinations(P, k):
            cov = 0
            for x in X:
                for u in adj[x]:
                    cov |= 1 << u
            if cov & qmask == qmask:
                return False
    return True


out("== (1) Lemma 2.8 versus brute force")
for n, mode in ((10, 'all'), (14, 'small+random'), (18, 'random')):
    gc = good_chords(n)
    sets = []
    if mode == 'all':
        sets = [list(S) for r in range(len(gc) + 1) for S in itertools.combinations(gc, r)]
    if mode == 'small+random':
        sets = [list(S) for r in range(4) for S in itertools.combinations(gc, r)]
    if mode != 'all':
        for _ in range(3000 if n == 14 else 500):
            sets.append([c for c in gc if rng.random() < rng.choice([0.1, 0.2, 0.3, 0.5])])
    bad = sum(criterion(n, S) != (not exists_tds_of_size(cycle_adj(n, S), n // 2)) for S in sets)
    out.check(bad == 0, f"n={n}: {len(sets)} chord sets, criterion == brute force for all")

out("== (2) gamma_t of cycles")
ok = True
for n in range(3, 25):
    g = gamma_t(cycle_adj(n))
    ok &= g == n // 2 + (-(-n // 4)) - n // 4
    if n % 4 == 2:
        ok &= g == n // 2 + 1
    elif n % 4 == 0:
        ok &= g == n // 2
    else:
        ok &= g == (n + 1) // 2
out.check(ok, "gamma_t(C_n) = floor(n/2)+ceil(n/4)-floor(n/4): n/2+1 (n=2 mod 4), n/2 (n=0 mod 4), ceil(n/2) (n odd), 3<=n<=24")

out("== (3) C_5")
c5 = cycle_adj(5)
out.check(is_npl(c5, [3, 1, 4, 2, 5]) and gamma_t(c5) == 3, "C_5 has the NPL (3,1,4,2,5) and gamma_t(C_5) = 3 > 5/2")

out("== (4) coordinates")
ok = True
for k in range(1, 26):
    n = 4 * k + 2
    q = 2 * k + 1
    allowed = set(map(frozenset, good_chords(n))) | {frozenset((i, (i + 1) % n)) for i in range(n)}
    for a in range(q):
        for b in range(q):
            u, v = 2 * a, 2 * b + 1
            off = ((k + 1) * b - (k + 1) * a) % q
            isedge = frozenset((u, v)) in allowed
            ok &= isedge == (off <= k)
            if off <= k:
                ok &= (v - u) % n == 4 * off + 1
                ok &= (frozenset((u, v)) in {frozenset((i, (i + 1) % n)) for i in range(n)}) == (off in (0, k))
    adj = Gk_adj(k)
    nb = {}
    for a in range(q):
        alpha = (k + 1) * a % q
        nb[alpha] = {(k + 1) * ((w - 1) // 2) % q for w in adj[2 * a]}
    ok &= nb[0] == set(range(k + 1))
    ok &= all(nb[k + 1 + j] == set(range(j + 1)) | {k + 1 + j} for j in range(k))
    ok &= all(nb[al] == {al, (al + k) % q} for al in range(1, k + 1))
out.check(ok, "k = 1..25: candidate edges <-> offset beta-alpha in {0..k} (offset t <-> forward length 4t+1; 0, k = cycle edges); G_k as described")
out.close()
