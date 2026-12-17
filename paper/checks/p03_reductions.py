"""Check p03: the known results of Asplund-Fox-Hamm used in Section 2 (Theorem 2.2, Lemmas 2.3, 2.4),
checked through the explicit labellings given in their proofs (no search, no SAT).

(1) AFH Theorem 1: the labelling f(v_i) = floor(n/2) + (i+1)/2 (i odd), i/2 (i even) of C_n = (v_1..v_n)
    is an NPL for 3 <= n <= NMAX with n != 2 (mod 4); for n = 2 (mod 4) its only failing vertex is v_n,
    with gcd 2.
(2) AFH Lemma 3 (chord closing a cycle of length = 0 mod 4) and Lemma 4 (odd cycle): for every
    n = 2 (mod 4), 6 <= n <= LMAX, and every chord {0, d}, 2 <= d <= n-2, d != 1 (mod 4), the labelling
    from the corresponding proof is a verified NPL of C_n + {0, d}.  By rotation this covers every chord
    {a, a+d}; so (with Lemma 2.5) every chord of a non-NP Hamiltonian graph has forward length = 1 (mod 4).
(3) The number of chords of forward length = 1 (mod 4) (lengths 5, 9, ..., n-5) is n(n-6)/8 = (2k+1)(k-1).
(4) Lemma 2.5 (adding an edge between vertices of degree >= 2 keeps an NPL): random sanity test.
"""
from npl_lib import *

NMAX = 400
LMAX = 130
out = Tee(__file__)


def thm1_label(n):
    # vertex v_i is stored at position i-1
    return [(n // 2 + (i + 1) // 2) if i % 2 else i // 2 for i in range(1, n + 1)]


out(f"== (1) AFH Theorem 1 labelling of C_n, 3 <= n <= {NMAX}")
ok1 = ok2 = True
for n in range(3, NMAX + 1):
    adj = cycle_adj(n)
    lab = thm1_label(n)
    if n % 4 != 2:
        ok1 &= is_npl(adj, lab)
    else:
        bad = bad_vertices(adj, lab)
        ok2 &= sorted(lab) == list(range(1, n + 1)) and bad == [n - 1] and \
            reduce(math.gcd, (lab[u] for u in adj[n - 1])) == 2
out.check(ok1, "NPL of C_n for every n != 2 (mod 4)")
out.check(ok2, "for n = 2 (mod 4) it is a bijection failing only at v_n, where the gcd is 2")
out("  labels for n = 5:", thm1_label(5), " n = 7:", thm1_label(7), " n = 8:", thm1_label(8))


def lemma3_label(n, d):
    """AFH Lemma 3 proof: C = (v_1..v_n), chord v_n v_{4k-1}; labelling (eq. (cycle)).
    For the chord {0, d} with d = 3 (mod 4) put v_n = 0 and v_i = i (1 <= i <= n-1); then v_d = d, d = 4k'-1."""
    assert d % 4 == 3
    lab = [0] * n
    f = thm1_label(n)  # f[i-1] = label of v_i
    for i in range(1, n + 1):
        vertex = 0 if i == n else i
        lab[vertex] = f[i - 1]
    return lab


def lemma4_label(n, d):
    """AFH Lemma 4 proof: chord v_1 v_k closing the odd cycle (v_1..v_k), k odd;
    labels 1..n/2 -> v_1, v_3, ..., v_{n-1}; n/2+1..n -> v_{k+1}, v_{k+3}, ..., v_n, v_2, v_4, ..., v_{k-1}.
    For the chord {0, d}, d even: v_i = i-1, k = d+1."""
    assert d % 2 == 0
    k = d + 1
    order_small = list(range(1, n, 2))                           # v_1, v_3, ..., v_{n-1}
    order_big = list(range(k + 1, n + 1, 2)) + list(range(2, k, 2))  # v_{k+1},...,v_n, v_2,...,v_{k-1}
    assert len(order_small) == n // 2 and len(order_big) == n // 2
    lab = [0] * n
    for L, i in enumerate(order_small, start=1):
        lab[i - 1] = L
    for L, i in enumerate(order_big, start=n // 2 + 1):
        lab[i - 1] = L
    return lab


out(f"== (2) AFH Lemmas 3 and 4: chords of length != 1 (mod 4), n = 2 (mod 4), 6 <= n <= {LMAX}")
ok = True; nchk = 0; survivors_ok = True
for n in range(6, LMAX + 1, 4):
    for d in range(2, n - 1):
        adj = cycle_adj(n, [(0, d)])
        if d % 2 == 0:
            lab = lemma4_label(n, d)
        elif d % 4 == 3:
            lab = lemma3_label(n, d)
            # the chord closes the cycle 0,1,...,d of length d+1 = 0 (mod 4)
            ok &= (d + 1) % 4 == 0
        else:
            # d = 1 (mod 4): both closed cycles have length = 2 (mod 4); neither lemma applies
            survivors_ok &= (d + 1) % 4 == 2 and (n - d + 1) % 4 == 2
            continue
        nchk += 1
        ok &= is_npl(adj, lab)
out.check(ok, f"{nchk} chords: the proof's labelling is a verified NPL of C_n + chord")
out.check(survivors_ok, "for d = 1 (mod 4) both cycles closed by the chord have length = 2 (mod 4)")

out("== (3) number of chords of forward length = 1 (mod 4)")
ok = all(len(good_chords(n)) == n * (n - 6) // 8 == (2 * ((n - 2) // 4) + 1) * ((n - 2) // 4 - 1)
         for n in range(6, 203, 4))
out.check(ok, "|good chords| = n(n-6)/8 = (2k+1)(k-1) for n = 6, 10, ..., 202")
out("  values n = 6..34:", [(n, len(good_chords(n))) for n in range(6, 35, 4)])
out.check([len(good_chords(n)) for n in range(6, 35, 4)] == [0, 5, 14, 27, 44, 65, 90, 119], "0, 5, 14, 27, 44, 65, 90, 119")

out("== (4) Lemma 2.5 sanity check: adding edges between vertices of degree >= 2 keeps an NPL")
rng = random.Random(2026)
ok = True; tried = 0
for n in (8, 9, 12, 16, 20):
    adj = cycle_adj(n)
    lab = thm1_label(n)
    assert is_npl(adj, lab)
    for _ in range(200):
        a, b = rng.sample(range(n), 2)
        adj[a].add(b); adj[b].add(a)
        tried += 1
        ok &= is_npl(adj, lab)
out.check(ok, f"{tried} random edge additions to C_n (n in 8, 9, 12, 16, 20): the AFH labelling stays an NPL")
out.close()
