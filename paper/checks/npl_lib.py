"""Shared helpers for the paper's check scripts (pure Python, no SAT solver, no third-party packages).

Conventions: vertices of an n-vertex graph are 0..n-1; adjacency is a list of sets; a labelling is a
list lab with lab[v] in 1..n.  A neighbourhood-prime labelling (NPL) is a bijection onto 1..n such that
for every vertex v of degree > 1, gcd{lab[u] : u in N(v)} = 1.
"""
import itertools
import math
import os
import random
import sys
from functools import reduce

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
NPL = os.path.dirname(PAPER)


class Tee:
    """print() to stdout and to <script>.log next to the script."""

    def __init__(self, script_file):
        self.path = os.path.splitext(os.path.abspath(script_file))[0] + '.log'
        self.fh = open(self.path, 'w', encoding='utf-8')
        self.ok = True

    def __call__(self, *a):
        s = ' '.join(str(x) for x in a)
        print(s, flush=True)
        self.fh.write(s + '\n')
        self.fh.flush()

    def check(self, cond, msg):
        self('  [OK]  ' if cond else '  [FAIL]', msg)
        if not cond:
            self.ok = False
        return cond

    def close(self):
        self('ALL OK' if self.ok else 'SOME CHECK FAILED')
        self.fh.close()


# ------------------------------------------------------------------ graphs
def cycle_adj(n, chords=()):
    adj = [set() for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].add(j); adj[j].add(i)
    for a, b in chords:
        assert a != b
        adj[a].add(b); adj[b].add(a)
    return adj


def edges_of(adj):
    return {frozenset((u, v)) for u in range(len(adj)) for v in adj[u]}


def num_edges(adj):
    return sum(len(s) for s in adj) // 2


def Gk_chords(k):
    """Chords of G_k (n = 4k+2): {0,4i+1}, 1<=i<=k-1, and {4i+1,4j+2}, 0<=i<j<=k-1."""
    A = [(0, 4 * i + 1) for i in range(1, k)]
    B = [(4 * i + 1, 4 * j + 2) for i in range(k) for j in range(i + 1, k)]
    return A, B


def Gk_adj(k):
    A, B = Gk_chords(k)
    return cycle_adj(4 * k + 2, A + B)


def Gk_lean_adj(k):
    """Mirror of the Lean definition  Gk k := SimpleGraph.fromRel r  with
    r a b := (a+1) % n = b  or  (a = 0 and b % 4 = 1)  or  (a % 4 = 1 and b % 4 = 2 and a < b).
    fromRel symmetrises r and removes loops."""
    n = 4 * k + 2

    def r(a, b):
        return (a + 1) % n == b or (a == 0 and b % 4 == 1) or (a % 4 == 1 and b % 4 == 2 and a < b)
    return [set(b for b in range(n) if b != a and (r(a, b) or r(b, a))) for a in range(n)]


def fwd(n, a, b):
    """forward length of the chord {a,b} as seen from a: (b - a) mod n."""
    return (b - a) % n


def good_chords(n):
    """Chords {i, i+d} of C_n with d = 1 (mod 4), 5 <= d <= n-5 (n = 2 mod 4)."""
    out = set()
    for i in range(n):
        for d in range(5, n - 4, 4):
            out.add(tuple(sorted((i, (i + d) % n))))
    return sorted(out)


def is_ham_order(adj, order):
    n = len(adj)
    return sorted(order) == list(range(n)) and all(order[(i + 1) % n] in adj[order[i]] for i in range(n))


# ------------------------------------------------------------------ labellings
def is_npl(adj, lab):
    n = len(adj)
    if sorted(lab) != list(range(1, n + 1)):
        return False
    return all(reduce(math.gcd, (lab[u] for u in adj[v])) == 1 for v in range(n) if len(adj[v]) > 1)


def bad_vertices(adj, lab):
    return [v for v in range(len(adj)) if len(adj[v]) > 1 and reduce(math.gcd, (lab[u] for u in adj[v])) != 1]


def primes_upto(m):
    return [p for p in range(2, m + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def has_npl_signature_search(adj):
    """Exact NPL existence, by backtracking over prime signatures (no parity shortcut, no SAT).
    The signature of a label L is the set of primes p <= n/2 dividing L.  A prime p > n/2 has a single
    multiple in 1..n, so it never divides all labels of a neighbourhood of size >= 2; hence whether a
    labelling is an NPL depends only on the signatures, and an NPL exists iff some assignment of
    signatures (with the right multiplicities) passes every check.  Returns a verified NPL or None."""
    n = len(adj)
    P = [p for p in primes_upto(n) if 2 * p <= n]
    sig = {L: frozenset(p for p in P if L % p == 0) for L in range(1, n + 1)}
    pool = {}
    for L in range(1, n + 1):
        pool.setdefault(sig[L], []).append(L)
    classes = sorted(pool, key=lambda s: (len(s), sorted(s)))
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    # BFS-ish order for earlier pruning
    seen, o2 = set(), []
    for s0 in order:
        if s0 in seen:
            continue
        q = [s0]
        while q:
            v = q.pop(0)
            if v in seen:
                continue
            seen.add(v); o2.append(v)
            q += sorted(u for u in adj[v] if u not in seen)
    pos = {v: i for i, v in enumerate(o2)}
    check_at = [[] for _ in range(n)]
    for v in range(n):
        if len(adj[v]) > 1:
            check_at[max(pos[u] for u in adj[v])].append(v)
    left = {c: len(pool[c]) for c in classes}
    assign = {}

    def ok(v):
        common = None
        for u in adj[v]:
            common = assign[u] if common is None else (common & assign[u])
            if not common:
                return True
        return not common

    def dfs(i):
        if i == n:
            return True
        v = o2[i]
        for c in classes:
            if left[c] == 0:
                continue
            left[c] -= 1; assign[v] = c
            if all(ok(w) for w in check_at[i]) and dfs(i + 1):
                return True
            left[c] += 1; del assign[v]
        return False
    if not dfs(0):
        return None
    used = {c: list(pool[c]) for c in classes}
    lab = [used[assign[v]].pop() for v in range(n)]
    assert is_npl(adj, lab)
    return lab


def find_npl_local(adj, rng, tries=300, steps=3000):
    """Min-conflicts local search; any result is verified by is_npl.  Returns None on failure (which
    proves nothing)."""
    n = len(adj)
    for _ in range(tries):
        lab = list(range(1, n + 1)); rng.shuffle(lab)
        b = bad_vertices(adj, lab)
        for _ in range(steps):
            if not b:
                assert is_npl(adj, lab)
                return lab
            v = rng.choice(b)
            u = rng.choice(sorted(adj[v]))
            best, bestc = None, None
            for w in range(n):
                if w == u:
                    continue
                lab[u], lab[w] = lab[w], lab[u]
                c = len(bad_vertices(adj, lab))
                lab[u], lab[w] = lab[w], lab[u]
                if bestc is None or c < bestc or (c == bestc and rng.random() < 0.3):
                    best, bestc = w, c
            lab[u], lab[best] = lab[best], lab[u]
            b = bad_vertices(adj, lab)
    return None


# ------------------------------------------------------------------ total domination
def nbr_masks(adj):
    return [sum(1 << u for u in adj[v]) for v in range(len(adj))]


def is_tds_mask(masks, tmask):
    return all(m & tmask for m in masks)


def exists_tds_of_size(adj, size):
    """Is there a set of exactly `size` vertices meeting every open neighbourhood? (brute force)"""
    n = len(adj)
    M = nbr_masks(adj)
    for T in itertools.combinations(range(n), size):
        tm = 0
        for t in T:
            tm |= 1 << t
        if is_tds_mask(M, tm):
            return True
    return False


def gamma_t(adj):
    """Total domination number by brute force (small n; every vertex must have a neighbour)."""
    n = len(adj)
    M = nbr_masks(adj)
    for r in range(1, n + 1):
        for T in itertools.combinations(range(n), r):
            tm = 0
            for t in T:
                tm |= 1 << t
            if is_tds_mask(M, tm):
                return r
    return None


def cover_number(adj, sources, targets):
    """min |X|, X subset of sources, such that every target has a neighbour in X."""
    tmask = sum(1 << t for t in targets)
    sm = [sum(1 << u for u in adj[s]) & tmask for s in sources]
    for r in range(0, len(sources) + 1):
        for X in itertools.combinations(sm, r):
            cov = 0
            for m in X:
                cov |= m
            if cov == tmask:
                return r
    return None


def parity_bipartite(adj):
    return all((u - v) % 2 for v in range(len(adj)) for u in adj[v])


# ------------------------------------------------------------------ isomorphism (small graphs)
def isomorphic(adj1, adj2):
    """Backtracking isomorphism test; returns a mapping or None."""
    n = len(adj1)
    if n != len(adj2) or num_edges(adj1) != num_edges(adj2):
        return None
    if sorted(len(s) for s in adj1) != sorted(len(s) for s in adj2):
        return None
    order = sorted(range(n), key=lambda v: -len(adj1[v]))
    m, used = {}, set()

    def bt(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if w in used or len(adj2[w]) != len(adj1[v]):
                continue
            if all((m[u] in adj2[w]) == (u in adj1[v]) for u in m):
                m[v] = w; used.add(w)
                if bt(i + 1):
                    return True
                del m[v]; used.discard(w)
        return False
    return dict(m) if bt(0) else None
