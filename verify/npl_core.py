# Core utilities for neighbourhood-prime labelling (NPL) checks.
# NPL of a graph on n vertices: bijection f: V -> {1..n}; for every v with deg(v) > 1,
# gcd{f(u) : u in N(v)} = 1.  NP = an NPL exists.
import itertools, math
from functools import reduce
from pysat.solvers import Solver


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def cycle_adj(n, chords=()):
    """Adjacency (list of sets) of C_n (i ~ i+1 mod n) plus the given chords."""
    adj = [set() for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].add(j); adj[j].add(i)
    for a, b in chords:
        assert a != b
        adj[a].add(b); adj[b].add(a)
    return adj


def num_edges(adj):
    return sum(len(s) for s in adj) // 2


def verify_labeling(adj, lab):
    """Independent, definition-level check that lab (list, lab[v] in 1..n) is an NPL."""
    n = len(adj)
    if sorted(lab) != list(range(1, n + 1)):
        return False
    for v in range(n):
        if len(adj[v]) > 1 and reduce(math.gcd, (lab[u] for u in adj[v])) != 1:
            return False
    return True


# ---------------------------------------------------------------- SAT (exact)
def _bijection_clauses(n, var):
    cl = []
    for v in range(n):
        lits = [var(v, L) for L in range(1, n + 1)]
        cl.append(lits)
        cl += [[-a, -b] for a, b in itertools.combinations(lits, 2)]
    for L in range(1, n + 1):
        lits = [var(v, L) for v in range(n)]
        cl.append(lits)
        cl += [[-a, -b] for a, b in itertools.combinations(lits, 2)]
    return cl


def _divisibility_projection(n, var, adj, top):
    """Redundant (implied) constraints that help CDCL with counting: d[v,p] <-> p | label(v),
    sum_v d[v,p] = floor(n/p) (totalizer), and for deg>1 vertices: some neighbour has not d[.,p]."""
    from pysat.card import CardEnc, EncType
    cl = []
    P = [p for p in primes_upto(n) if 2 * p <= n]
    for p in P:
        d = []
        for v in range(n):
            top += 1
            d.append(top)
            mult = [var(v, L) for L in range(1, n + 1) if L % p == 0]
            cl.append([-top] + mult)
            cl += [[-x, top] for x in mult]
        enc = CardEnc.equals(lits=d, bound=n // p, top_id=top, encoding=EncType.totalizer)
        top = max(top, enc.nv)
        cl += enc.clauses
        for v in range(n):
            if len(adj[v]) > 1:
                cl.append([-d[u] for u in adj[v]])
    return cl, top


def sat_npl(adj, solver='cadical153', redundant=True):
    """Exact: returns an NPL (verified) or None if none exists.
    Only primes p <= n/2 are encoded (a prime p > n/2 has one multiple <= n, so it cannot divide
    two distinct labels); dropping constraints can only make UNSAT harder, so UNSAT stays sound.
    `redundant` adds constraints implied by the bijection (sound) to speed up UNSAT proofs."""
    n = len(adj)
    var = lambda v, L: v * n + L
    cl = _bijection_clauses(n, var)
    P = [p for p in primes_upto(n) if 2 * p <= n]
    for v in range(n):
        if len(adj[v]) > 1:
            for p in P:
                cl.append([var(u, L) for u in adj[v] for L in range(1, n + 1) if L % p])
    if redundant:
        extra, _ = _divisibility_projection(n, var, adj, n * n)
        cl += extra
    with Solver(name=solver, bootstrap_with=cl) as s:
        if not s.solve():
            return None
        m = set(x for x in s.get_model() if x > 0)
    lab = [next(L for L in range(1, n + 1) if var(v, L) in m) for v in range(n)]
    assert verify_labeling(adj, lab), "SAT model is not an NPL?!"
    return lab


class CycleChordNP:
    """Incremental exact NP test for graphs C_n + S, S a subset of a fixed chord list."""

    def __init__(self, n, chords, solver='cadical153'):
        self.n, self.chords = n, list(chords)
        var = lambda v, L: v * n + L
        self.var = var
        top = [n * n]

        def new():
            top[0] += 1
            return top[0]
        cl = _bijection_clauses(n, var)
        P = [p for p in primes_upto(n) if 2 * p <= n]
        from pysat.card import CardEnc, EncType
        nm = {}
        for p in P:
            ds = []
            for u in range(n):
                d = new()  # d <-> p | label(u);  nm := -d  (label not a multiple of p)
                mult = [var(u, L) for L in range(1, n + 1) if L % p == 0]
                cl.append([-d] + mult)
                cl += [[-x, d] for x in mult]
                nm[u, p] = -d
                ds.append(d)
            # implied by the bijection: exactly floor(n/p) labels are multiples of p
            enc = CardEnc.equals(lits=ds, bound=n // p, top_id=top[0], encoding=EncType.totalizer)
            top[0] = max(top[0], enc.nv)
            cl += enc.clauses
        self.y = [new() for _ in self.chords]
        extra = {(v, p): [] for v in range(n) for p in P}
        for ci, (a, b) in enumerate(self.chords):
            for p in P:
                for v, w in ((a, b), (b, a)):
                    t = new()
                    cl.append([-t, self.y[ci]])
                    cl.append([-t, nm[w, p]])
                    extra[v, p].append(t)
        for v in range(n):
            for p in P:
                cl.append([nm[(v - 1) % n, p], nm[(v + 1) % n, p]] + extra[v, p])
        self.s = Solver(name=solver, bootstrap_with=cl)

    def solve(self, S):
        """S: iterable of chord indices. Returns verified NPL or None (exact)."""
        S = set(S)
        ass = [self.y[c] if c in S else -self.y[c] for c in range(len(self.chords))]
        if not self.s.solve(assumptions=ass):
            return None
        m = set(x for x in self.s.get_model() if x > 0)
        n = self.n
        lab = [next(L for L in range(1, n + 1) if self.var(v, L) in m) for v in range(n)]
        adj = cycle_adj(n, [self.chords[c] for c in S])
        assert verify_labeling(adj, lab), "incremental SAT model is not an NPL?!"
        return lab


# ------------------------------------------------ independent exact backtracking
def exact_npl_bt(adj):
    """Exact NPL existence by DFS over prime-signature classes (no SAT). Small n only."""
    n = len(adj)
    P = [p for p in primes_upto(n) if 2 * p <= n]
    sig = {L: frozenset(p for p in P if L % p == 0) for L in range(1, n + 1)}
    cnt = {}
    for L in range(1, n + 1):
        cnt[sig[L]] = cnt.get(sig[L], 0) + 1
    classes = sorted(cnt, key=lambda s: (len(s), sorted(s)))
    order, seen = [], set()
    for s0 in sorted(range(n), key=lambda v: -len(adj[v])):
        if s0 in seen:
            continue
        q = [s0]
        while q:
            v = q.pop(0)
            if v in seen:
                continue
            seen.add(v); order.append(v)
            q += [u for u in adj[v] if u not in seen]
    pos = {v: i for i, v in enumerate(order)}
    check_at = [[] for _ in range(n)]
    for v in range(n):
        if len(adj[v]) > 1:
            check_at[max(pos[u] for u in adj[v])].append(v)
    assign, left = {}, dict(cnt)

    def ok(v):
        common = None
        for u in adj[v]:
            common = assign[u] if common is None else common & assign[u]
            if not common:
                return True
        return not common

    def dfs(i):
        if i == n:
            return True
        v = order[i]
        for c in classes:
            if left[c] == 0:
                continue
            left[c] -= 1; assign[v] = c
            if all(ok(w) for w in check_at[i]) and dfs(i + 1):
                return True
            left[c] += 1; del assign[v]
        return False
    return dfs(0)


# ------------------------------------------------------------ total domination
def masks_of(adj):
    return [sum(1 << u for u in adj[v]) for v in range(len(adj))]


def gamma_t_general(adj, upto=None):
    """Exact total domination number by brute force over subsets (small n)."""
    n = len(adj)
    M = masks_of(adj)
    full = (1 << n) - 1
    for k in range(1, (upto or n) + 1):
        for T in itertools.combinations(range(n), k):
            cov = 0
            for t in T:
                cov |= M[t]
            if cov == full:
                return k
    return None


def cover_number(adj, sources, targets):
    """min |X|, X subset of sources, with every target having a neighbour in X."""
    tmask = sum(1 << t for t in targets)
    M = [(s, masks_of_one(adj, s) & tmask) for s in sources]
    for k in range(0, len(sources) + 1):
        for X in itertools.combinations(M, k):
            cov = 0
            for _, m in X:
                cov |= m
            if cov == tmask:
                return k
    return None


def masks_of_one(adj, v):
    return sum(1 << u for u in adj[v])


def is_bipartite_parity(adj):
    return all((u - v) % 2 == 1 for v in range(len(adj)) for u in adj[v])


def gamma_t_bipartite(adj):
    """For a graph whose edges all join opposite parities: gamma_t = tau(E->O) + tau(O->E)."""
    n = len(adj)
    assert is_bipartite_parity(adj)
    E = [v for v in range(n) if v % 2 == 0]
    O = [v for v in range(n) if v % 2 == 1]
    return cover_number(adj, E, O) + cover_number(adj, O, E)


# --------------------------------------------------------------- chord spaces
def good_chords(n):
    """Chords {i,j} of C_n with forward difference = 1 (mod 4), excluding cycle edges."""
    out = set()
    for i in range(n):
        for d in range(5, n - 4, 4):
            out.add(tuple(sorted((i, (i + d) % n))))
    return sorted(out)


def all_chords(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n) if (j - i) % n not in (1, n - 1)]


class ChordSpace:
    """Chord list closed under the dihedral group of C_n; canonical forms of chord bitmasks."""

    def __init__(self, n, chords):
        self.n, self.chords = n, list(chords)
        self.idx = {frozenset(c): i for i, c in enumerate(self.chords)}
        self.perms = []
        for s in range(n):
            for refl in (False, True):
                f = (lambda v, s=s: (s - v) % n) if refl else (lambda v, s=s: (v + s) % n)
                self.perms.append([self.idx[frozenset((f(a), f(b)))] for a, b in self.chords])

    def canon(self, mask):
        bits = [i for i in range(len(self.chords)) if mask >> i & 1]
        best = None
        for p in self.perms:
            m = 0
            for i in bits:
                m |= 1 << p[i]
            if best is None or m < best:
                best = m
        return best

    def to_chords(self, mask):
        return [self.chords[i] for i in range(len(self.chords)) if mask >> i & 1]


def Gk_chords(k):
    """The vetting agent's family: chords {0,4i+1} (1<=i<=k-1), {4i+1,4j+2} (0<=i<j<=k-1)."""
    return [(0, 4 * i + 1) for i in range(1, k)] + \
           [(4 * i + 1, 4 * j + 2) for i in range(k) for j in range(i + 1, k)]


def Gk_lean_adj(k):
    """Adjacency exactly as the Lean definition Gk := fromRel GkRel (mirror of the Lean code)."""
    n = 4 * k + 2

    def rel(a, b):
        return (a + 1) % n == b or (a == 0 and b % 4 == 1) or (a % 4 == 1 and b % 4 == 2 and a < b)
    adj = [set() for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b and (rel(a, b) or rel(b, a)):
                adj[a].add(b)
    return adj
