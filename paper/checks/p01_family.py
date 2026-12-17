"""Check p01: structure of the graphs G_k (Section 3 of main.tex).

For k = 1..KMAX:
  * the chord description of G_k agrees with a mirror of the Lean definition (fromRel of r);
  * the chord families are disjoint, contain no cycle edge, and every chord has forward length = 1 (mod 4)
    with both arcs of length >= 5; every edge joins an even and an odd vertex;
  * the neighbourhood formulas (a)-(g) of Lemma 3.2 and the degree formulas;
  * |E(G_k)| = n + (k-1)(k+2)/2, 2|E| = 2n + (k-1)(k+2), and (k-1)(k+2)/2 = (n^2-36)/32;
  * the identity order 0,1,...,n-1 is a Hamiltonian cycle;
  * v -> 1 - v (mod n) is an automorphism exchanging the parity classes (Remark 3.4).
Also: 3|E| > 4n  <=>  k >= 3 (k = 1..2000); 3k^2-5k-10 for k = 1..6; Table 1 (tab:family, Section 3).
"""
from fractions import Fraction
from npl_lib import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
out = Tee(__file__)
out(f"== p01: structure of G_k, k = 1..{KMAX}")

all_ok = dict(lean=True, chords=True, nbhd=True, deg=True, edges=True, ham=True, bip=True, refl=True)
for k in range(1, KMAX + 1):
    n = 4 * k + 2
    A, B = Gk_chords(k)
    adj = Gk_adj(k)
    lean = Gk_lean_adj(k)
    all_ok['lean'] &= adj == lean
    cyc = {frozenset((i, (i + 1) % n)) for i in range(n)}
    ch = [frozenset(c) for c in A + B]
    all_ok['chords'] &= (len(set(ch)) == len(ch) and not (set(ch) & cyc)
                         and not (set(map(frozenset, A)) & set(map(frozenset, B)))
                         and all(fwd(n, a, b) % 4 == 1 and fwd(n, b, a) % 4 == 1 and 5 <= fwd(n, a, b) <= n - 5
                                 for a, b in A + B))
    N = lambda v: adj[v]
    nb = (N(0) == {4 * i + 1 for i in range(0, k + 1)}
          and N(1) == {0} | {4 * j + 2 for j in range(0, k)}
          and all(N(4 * i + 1) == {0, 4 * i} | {4 * j + 2 for j in range(i, k)} for i in range(1, k))
          and N(4 * k + 1) == {4 * k, 0}
          and all(N(4 * j + 2) == {4 * j + 3} | {4 * i + 1 for i in range(0, j + 1)} for j in range(0, k))
          and all(N(4 * m + 3) == {4 * m + 2, 4 * m + 4} for m in range(0, k))
          and all(N(4 * m) == {4 * m - 1, 4 * m + 1} for m in range(1, k + 1)))
    # the seven families (a)-(g) cover every vertex exactly once
    fam = [0, 1] + [4 * i + 1 for i in range(1, k)] + [4 * k + 1] + [4 * j + 2 for j in range(k)] + \
          [4 * m + 3 for m in range(k)] + [4 * m for m in range(1, k + 1)]
    nb &= sorted(fam) == list(range(n))
    all_ok['nbhd'] &= nb
    deg = [len(s) for s in adj]
    dexp = [2] * n
    dexp[0] = k + 1; dexp[1] = k + 1
    for i in range(1, k):
        dexp[4 * i + 1] = k + 2 - i
    for j in range(k):
        dexp[4 * j + 2] = j + 2
    all_ok['deg'] &= deg == dexp and min(deg) >= 2
    E = num_edges(adj)
    all_ok['edges'] &= (E == n + (k - 1) * (k + 2) // 2 and 2 * E == 2 * n + (k - 1) * (k + 2)
                        and E == n + len(A) + len(B) and len(A) == k - 1 and len(B) == k * (k - 1) // 2
                        and Fraction((k - 1) * (k + 2), 2) == Fraction(n * n - 36, 32))
    all_ok['ham'] &= is_ham_order(adj, list(range(n)))
    all_ok['bip'] &= parity_bipartite(adj)
    r = lambda v: (1 - v) % n
    all_ok['refl'] &= all({r(u) for u in adj[v]} == adj[r(v)] for v in range(n)) and all((r(v) - v) % 2 for v in range(n))

out.check(all_ok['lean'], "chord description == mirror of the Lean relation (fromRel)")
out.check(all_ok['chords'], "chords distinct, not cycle edges, families A and B disjoint, all forward lengths = 1 mod 4 in [5, n-5]")
out.check(all_ok['nbhd'], "neighbourhood formulas (a)-(g) of Lemma 3.2, and the seven families partition V")
out.check(all_ok['deg'], "degrees: deg0 = deg1 = k+1, deg(4i+1) = k+2-i (1<=i<=k-1), deg(4j+2) = j+2, else 2; min degree >= 2")
out.check(all_ok['edges'], "|E| = n + (k-1) + k(k-1)/2 = n + (k-1)(k+2)/2 = n + (n^2-36)/32")
out.check(all_ok['ham'], "identity order 0,1,...,n-1 is a Hamiltonian cycle")
out.check(all_ok['bip'], "every edge joins an even and an odd vertex")
out.check(all_ok['refl'], "v -> 1-v (mod n) is an automorphism exchanging even and odd vertices")

out("== edge count versus n + n/3")
thr = [k for k in range(1, 2001) if 3 * (4 * k + 2 + (k - 1) * (k + 2) // 2) > 4 * (4 * k + 2)]
out.check(thr == list(range(3, 2001)), "3|E(G_k)| > 4n exactly for k >= 3 (k = 1..2000)")
vals = [3 * k * k - 5 * k - 10 for k in range(1, 7)]
out("  3k^2 - 5k - 10 for k = 1..6:", vals)
out.check(vals == [-12, -8, 2, 18, 40, 68], "values -12, -8, 2, 18, 40, 68")
out.check(all(((k - 1) * (k + 2)) % 2 == 0 for k in range(1, 2001)), "(k-1)(k+2) is even, so |E| is an integer")
out("  table (k, n, |E(G_k)|, n + n/3, n + n/3 as fraction, exceeds?):")
rows = []
for k in range(1, 9):
    n = 4 * k + 2
    E = num_edges(Gk_adj(k))
    rows.append((k, n, E, Fraction(4 * n, 3)))
    out(f"   k={k} n={n} |E|={E} n+n/3={float(Fraction(4*n,3)):.2f} ({Fraction(4*n,3)}) exceeds={E > Fraction(4*n,3)}")
out.check([r[2] for r in rows] == [6, 12, 19, 27, 36, 46, 57, 69], "edge counts 6, 12, 19, 27, 36, 46, 57, 69 for k = 1..8")
out.check(Fraction(4 * 14, 3) == Fraction(56, 3) and Fraction(4 * 18, 3) == 24, "n + n/3 = 56/3 (n = 14), 24 (n = 18)")

out("== G_3 (n = 14) and G_4 (n = 18) in detail")
A, B = Gk_chords(3)
out("  G_3 chords:", A + B)
out.check(A + B == [(0, 5), (0, 9), (1, 6), (1, 10), (5, 10)], "G_3 chords {0,5},{0,9},{1,6},{1,10},{5,10}")
adj3 = Gk_adj(3)
for v in (0, 1, 5, 6, 9, 10):
    out(f"  N({v}) = {sorted(adj3[v])}")
out("  degrees of G_3:", [len(s) for s in adj3])
A4, B4 = Gk_chords(4)
out("  G_4 chords:", A4 + B4, " count", len(A4 + B4))
out.check(len(A4 + B4) == 9 and num_edges(Gk_adj(4)) == 27, "G_4 has 9 chords and 27 edges")
out("  G_2 chords:", sum(Gk_chords(2), []))
out.check(sum(Gk_chords(2), []) == [(0, 5), (1, 6)], "G_2 = C_10 + {0,5} + {1,6}")
out.check(Gk_adj(1) == cycle_adj(6), "G_1 = C_6")
out.close()
