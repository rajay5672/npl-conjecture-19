"""Check p02: G_k is not neighborhood-prime (Section 4 of main.tex), by methods independent of the proof.

(a) Exact, definition-level search over prime signatures (no parity argument, no SAT): G_1, G_2, G_3
    have no NPL; controls C_8, C_10 + {0,3}, C_14 + {0,3} do have one (verified).
(b) Brute force over all C(n, n/2) vertex sets for k <= 5: no set of n/2 vertices meets every
    neighbourhood (so the n/2 odd labels cannot be placed; Lemma 2.6).
(c) gamma_t(G_k) = 2k+2 for k <= KMAX, via the cover numbers tau(E->O) = tau(O->E) = k+1, and the
    explicit total dominating set D = {0} u {4m : 1<=m<=k} u {1} u {4m+3 : 0<=m<=k-1} of size 2k+2 for k <= 60.
(d) The individual claims of the proof of Theorem 4.1, for EVERY total dominating set T of G_k, k <= 5:
    |T n B_i| >= 2 for all blocks; if 1 not in T then some m < k has {4m+3, 4m+5} in T;
    if 0 not in T then some M < k has {4M+2, 4M+4} in T; and |T| >= 2k+2.
"""
import time
from npl_lib import *

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
out = Tee(__file__)

out("== (a) exact signature search (definition level)")
for k in (1, 2, 3):
    t0 = time.time()
    lab = has_npl_signature_search(Gk_adj(k))
    out.check(lab is None, f"G_{k} (n={4*k+2}) has no NPL  [{time.time()-t0:.1f}s]")
for name, adj in (("C_8", cycle_adj(8)), ("C_10 + {0,3}", cycle_adj(10, [(0, 3)])), ("C_14 + {0,3}", cycle_adj(14, [(0, 3)])),
                  ("C_10 + {0,2}", cycle_adj(10, [(0, 2)]))):
    lab = has_npl_signature_search(adj)
    out.check(lab is not None and is_npl(adj, lab), f"control {name} has a verified NPL {lab}")

out("== (b) no n/2 vertices meet every neighbourhood (all C(n, n/2) sets)")
for k in range(1, 6):
    n = 4 * k + 2
    t0 = time.time()
    M = nbr_masks(Gk_adj(k))
    cnt = hits = 0
    for T in itertools.combinations(range(n), n // 2):
        cnt += 1
        tm = 0
        for t in T:
            tm |= 1 << t
        if all(m & tm for m in M):
            hits += 1
    out.check(hits == 0, f"k={k} n={n}: {cnt} sets of size {n//2}, {hits} meet every neighbourhood  [{time.time()-t0:.1f}s]")

out(f"== (c) gamma_t(G_k) = 2k+2, k = 1..{KMAX}")
for k in range(1, KMAX + 1):
    n = 4 * k + 2
    adj = Gk_adj(k)
    E = [v for v in range(n) if v % 2 == 0]
    O = [v for v in range(n) if v % 2 == 1]
    t0 = time.time()
    tEO, tOE = cover_number(adj, E, O), cover_number(adj, O, E)
    out.check(tEO == k + 1 and tOE == k + 1, f"k={k} n={n}: tau(E->O)={tEO}, tau(O->E)={tOE}, gamma_t={tEO+tOE} = 2k+2 > n/2 = {n//2}  [{time.time()-t0:.1f}s]")
ok = True
for k in range(1, 61):
    n = 4 * k + 2
    adj = Gk_adj(k)
    D = {0, 1} | {4 * m for m in range(1, k + 1)} | {4 * m + 3 for m in range(k)}
    ok &= len(D) == 2 * k + 2 and all(adj[v] & D for v in range(n))
out.check(ok, "explicit total dominating set {0,1} u {4m: 1<=m<=k} u {4m+3: 0<=m<k} of size 2k+2, k = 1..60")
out.check(all(gamma_t(Gk_adj(k)) == 2 * k + 2 for k in (1, 2, 3)), "gamma_t by plain brute force over all vertex sets, k = 1, 2, 3")

out("== (d) the claims of the proof of Theorem 4.1, for every total dominating set T, k = 1..5")
for k in range(1, 6):
    n = 4 * k + 2
    adj = Gk_adj(k)
    M = nbr_masks(adj)
    blocks = [[4 * i + 2, 4 * i + 3, 4 * i + 4, 4 * i + 5] for i in range(k)]
    assert sorted([0, 1] + sum(blocks, [])) == list(range(n))
    t0 = time.time()
    ntds = 0; fails = 0; minsize = n
    for tm in range(1 << n):
        if not all(m & tm for m in M):
            continue
        ntds += 1
        inT = lambda v: (tm >> v) & 1
        c1 = all(sum(inT(v) for v in b) >= 2 for b in blocks)
        c2 = inT(1) or any(inT(4 * m + 3) and inT(4 * m + 5) for m in range(k))
        c3 = inT(0) or any(inT(4 * M_ + 2) and inT(4 * M_ + 4) for M_ in range(k))
        # the extra counting step: sum over blocks >= 2k + [1 notin T] + [0 notin T]
        c4 = sum(inT(v) for v in range(2, n)) >= 2 * k + (1 - inT(1)) + (1 - inT(0))
        sz = bin(tm).count('1')
        minsize = min(minsize, sz)
        if not (c1 and c2 and c3 and c4 and sz >= 2 * k + 2):
            fails += 1
    out.check(fails == 0 and minsize == 2 * k + 2,
              f"k={k} n={n}: {ntds} total dominating sets, all satisfy Claims 1-3 and the count; minimum size {minsize}  [{time.time()-t0:.1f}s]")
out.close()
