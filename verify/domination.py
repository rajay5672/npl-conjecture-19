# Fast test of gamma_t(C_n + S) > n/2 for S a set of good chords (n = 4k+2).
# The graph is bipartite (evens/odds, 2k+1 each) and gamma_t = tau(E->O) + tau(O->E);
# on C_n each tau equals k+1 and chords only lower it, so gamma_t > n/2 <=> neither side can be
# dominated by k vertices of the other side.
import itertools


class DomTable:
    def __init__(self, n, chords):
        assert n % 4 == 2
        self.n, self.k = n, (n - 2) // 4
        idx = {}
        for i, (a, b) in enumerate(chords):
            idx[a, b] = i; idx[b, a] = i
        self.rows = []  # for each dominator set X: list of option masks (one per uncovered vertex)
        k = self.k
        for par in (0, 1):
            P = [v for v in range(n) if v % 2 == par]
            Q = [v for v in range(n) if v % 2 != par]
            for X in itertools.combinations(P, k):
                cov = set()
                for x in X:
                    cov.add((x - 1) % n); cov.add((x + 1) % n)
                U = [q for q in Q if q not in cov]
                opts = []
                for u in U:
                    m = 0
                    for x in X:
                        if (u, x) in idx:
                            m |= 1 << idx[u, x]
                    opts.append(m)
                if all(opts):  # otherwise X can never dominate
                    self.rows.append((X, U, opts))

    def exceeds_half(self, smask):
        """True iff gamma_t(C_n + S) > n/2 (no k-set of one side dominates the other side)."""
        for X, U, opts in self.rows:
            if all(smask & m for m in opts):
                return False
        return True
