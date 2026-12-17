"""Check p04: comparison with Asplund-Fox-Hamm [AFH] (Sections 1, 2 and 5 of main.tex).

(1) The statements quoted in main.tex occur verbatim in the arXiv v1 source (sources/...NPLresults.tex)
    and in main.tex (up to whitespace),
    and the numbering (Theorem 1, Lemmas 3 and 4, Proposition 17, Conjecture 19, Figure 6, Theorem 21,
    Figure 11, Conjecture 29) is what LaTeX assigns (shared theorem counter; comment blocks removed),
    and what the arXiv PDF shows (sources/...pdftotext.txt).
(2) Proposition 17 as stated (with the floor) versus the bound n + n(n-6)/8 given by its proof; the
    statement is contradicted at n = 10 by C_10 + {0,5} (11 edges) and G_2 (12 edges); for n = 2 (mod 4),
    n <= 2002, n != 10, the stated bound is >= |E(G_k)|.
(3) Figure 6 of [AFH], as we read it: 18 vertices, 24 edges, Hamiltonian (outer boundary), the 6 other
    edges are chords of forward length = 1 (mod 4), gamma_t = 10 > 9, so not NP; and 24 = n + n/3.
(4) Figure 11 of [AFH], as we read three of its panels: C_10, C_10 + a length-5 chord, and G_2; the
    computed list of non-NP Hamiltonian graphs of order 10 (three graphs) agrees with this.

Part (1) needs two third-party files that are NOT included in this repository (they are the work of
the authors of [AFH] and are not ours to redistribute). To run part (1):
  * download the arXiv source https://arxiv.org/e-print/1804.02473v1 (a gzipped tar archive) and save
    the file NPLresults.tex from it as  paper/sources/arxiv_1804.02473v1_NPLresults.tex ;
  * download https://arxiv.org/pdf/1804.02473v1 and save the output of  pdftotext -layout  on it as
    paper/sources/arxiv_1804.02473v1_pdftotext.txt .
(Or put both files in another directory and set the environment variable AFH_SOURCES_DIR to it.)
The files used for p04_paper_comparison.log had these SHA-256 checksums when downloaded on 2026-12-16:
  e-print archive  2746d94eda6a6d2a93cdc67ea4116a5c00675404501da8efb7bde847bd135dd6
  PDF              fc535f27385b1e0e3a8a406628a28f1927f623c1b640b70b773da4a509e6705d
Without these files, part (1) is skipped and parts (2)-(4) still run.
"""
import re
from fractions import Fraction
from npl_lib import *

out = Tee(__file__)
SRCDIR = os.environ.get('AFH_SOURCES_DIR') or os.path.join(PAPER, 'sources')
SRC = os.path.join(SRCDIR, 'arxiv_1804.02473v1_NPLresults.tex')
PDFTXT = os.path.join(SRCDIR, 'arxiv_1804.02473v1_pdftotext.txt')
HAVE_SOURCES = os.path.exists(SRC) and os.path.exists(PDFTXT)
main = open(os.path.join(PAPER, 'main.tex'), encoding='utf-8').read() if os.path.exists(os.path.join(PAPER, 'main.tex')) else ''

out("== (1) quotations and numbering")
if not HAVE_SOURCES:
    out("  SKIPPED: the arXiv source and PDF text of [AFH] are not present (see the docstring of this script)")
else:
    src = open(SRC, encoding='utf-8', errors='replace').read()
    pdf = open(PDFTXT, encoding='utf-8', errors='replace').read()
    quotes = {
        'Theorem 1': r"Let $G$ be a graph of order $n$ such that $n\not\equiv 2\pmod{4}$.  If $G$ is Hamiltonian, then $G$ has a neighborhood-prime labeling.",
        'Lemma 3': r"If the graph $G$ contains a Hamilton cycle $C$ and a chord that forms a cycle of length $4k$ for some positive $k\in \mathbb{Z}$ using only the chord and edges from $C$, then $G$ is neighborhood-prime.",
        'Lemma 4': r"If $G$ is Hamiltonian and contains an odd cycle then $G$ is neighborhood-prime.",
        'edge addition': r"Second, if a graph $G$ is neighborhood-prime, then the graph formed by adding an edge in $G$ between two vertices of degree at least 2 is still neighborhood-prime.",
        'Proposition 17': r"A Hamiltonian graph of order $n$ with $|E|> n\left\lfloor\frac{n-6}{8}\right\rfloor+n$ is neighborhood-prime.",
        'Prop 17 proof': r"There are $\frac{n-6}{4}$ such chords in $C$ for each vertex in $V(G)$, but half of these chords will be duplicates. Hence there are at most $n\frac{n-6}{8}$ chords in $C$ in addition to the $n$ edges from $C$ itself",
        'Conjecture 19': r"A Hamiltonian graph with more than $n+\frac{n}{3}$ edges is neighborhood-prime.",
        'Figure 6 text': r"would be a sharp example of a graph that is not neighborhood-prime with $n+n/3$ edges.",
        'Conjecture 29': r"If $G$ has $\delta(G)\geq 3$, then $G$ is neighborhood-prime.",
        'Figure 6 program': r"it is not possible to place all of the even numbers from 1 to 18 inclusive on the vertices",
        'NPL definition': r"for each $v\in V(G)$ of degree greater than $1$, the greatest common divisor ($\gcd$) of the labels of the vertices in $N(v)$ is $1$",
    }
    ws = lambda t: re.sub(r'\s+', ' ', t)
    for name, q in quotes.items():
        out.check(q in src, f"{name}: quoted text occurs verbatim in the arXiv v1 source")
    in_main = ['Theorem 1', 'Lemma 3', 'Lemma 4', 'edge addition', 'Proposition 17', 'Prop 17 proof', 'Conjecture 19',
               'Figure 6 text', 'Figure 6 program']
    for name in in_main:
        out.check(ws(quotes[name]) in ws(main), f"{name}: main.tex quotes exactly this text")

    s = re.sub(r'\\begin\{comment\}.*?\\end\{comment\}', '', src, flags=re.S)
    s = '\n'.join(re.sub(r'(?<!\\)%.*', '', l) for l in s.split('\n'))
    shared = ['theorem', 'corollary', 'obs', 'lemma', 'proposition', 'conjecture', 'definition', 'example', 'remark', 'fact']
    num, fig, cnt, fcnt = {}, {}, 0, 0
    for m in re.finditer(r'\\begin\{(\w+)\}', s):
        env = m.group(1)
        if env in shared or env == 'figure':
            body = s[m.end():s.find('\\end{' + env + '}', m.end())]
            lab = re.search(r'\\label\{([^}]*)\}', body)
            if env == 'figure':
                fcnt += 1
                if lab: fig[lab.group(1)] = fcnt
            else:
                cnt += 1
                if lab: num[lab.group(1)] = (env, cnt)
                if 'delta(G)\\geq 3' in body and env == 'conjecture':
                    num['mindeg3'] = (env, cnt)
    expect = {'Hamiltonian': ('theorem', 1), 'HamChord4k': ('lemma', 3), 'oddCycle': ('lemma', 4),
              'ham_max_edges': ('proposition', 17), 'ham_min_edges': ('conjecture', 19), 'small_thm': ('theorem', 21),
              'mindeg3': ('conjecture', 29)}
    for lab, e in expect.items():
        out.check(num.get(lab) == e, f"source label {lab}: {num.get(lab)} == {e}")
    out.check(fig.get('cong_sharp_example') == 6 and fig.get('non_np_graphs') == 11, f"Figure 6 = cong_sharp_example, Figure 11 = non_np_graphs ({fig})")
    pages = pdf.split('\f')
    pg = lambda pat: [i + 1 for i, p in enumerate(pages) if re.search(pat, p, flags=re.S)]
    out("  PDF pages: Theorem 1", pg(r'Theorem 1\. Let'), "Lemma 3", pg(r'Lemma 3\. If'), "Lemma 4", pg(r'Lemma 4\. If'),
        "Proposition 17", pg(r'Proposition 17\.'), "Conjecture 19", pg(r'Conjecture\s+19\.'), "Figure 6", pg(r'Figure 6: Sharp'),
        "Theorem 21", pg(r'Theorem 21\. The graphs'), "Figure 11", pg(r'Figure 11: All graphs'), "Conjecture 29", pg(r'Conjecture 29\.'),
        "observations", pg(r'Two powerful observations'), pg(r'second observation'))
    out.check(pg(r'Proposition 17\.') == [9] and pg(r'Conjecture\s+19\.') == [9] and pg(r'Figure 6: Sharp') == [10]
              and pg(r'Theorem 1\. Let') == [3] and pg(r'Lemma 3\. If') == [3] and pg(r'Lemma 4\. If') == [4]
              and pg(r'Figure 11: All graphs') == [21] and pg(r'Theorem 21\. The graphs') == [11],
              "PDF: Thm 1 p.3, Lem 3 p.3, Lem 4 p.4, Prop 17 p.9, Conj 19 p.9, Fig 6 p.10, Thm 21 p.11, Fig 11 p.21")
    out.check(len(pages) - (1 if pages[-1].strip() == '' else 0) == 21, f"the arXiv PDF has 21 pages ({len(pages)} form-feed chunks)")

out("== (2) Proposition 17: stated bound versus the bound proved")
F1 = lambda n: n + n * ((n - 6) // 8)          # as stated
F2 = lambda n: n + Fraction(n * (n - 6), 8)     # as proved
GK = lambda n: n + ((n - 2) // 4 - 1) * ((n - 2) // 4 + 2) // 2
for n in range(6, 35, 4):
    out(f"  n={n}: n + n*floor((n-6)/8) = {F1(n)}, n + n(n-6)/8 = {F2(n)}, |E(G_k)| = {GK(n)}, n + n/3 = {float(Fraction(4*n,3)):.2f}")
out.check(all(F1(n) == F2(n) for n in range(6, 2003, 8)), "the two forms agree for n = 6 (mod 8)")
out.check(all(F2(n) - F1(n) == Fraction(n, 2) for n in range(10, 2003, 8)), "for n = 2 (mod 8) the stated bound is smaller by n/2")
viol = [n for n in range(6, 2003, 4) if GK(n) > F1(n)]
out.check(viol == [10], f"n = 2 (mod 4), 6 <= n <= 2002: |E(G_k)| exceeds the stated bound only for n in {viol}")
out.check(all(GK(n) <= F2(n) for n in range(6, 2003, 4)), "|E(G_k)| <= n + n(n-6)/8 for all n = 2 (mod 4) <= 2002")
out.check(F1(10) == 10 and F2(10) == 15 and F1(18) == 36 and F2(18) == 45, "n=10: 10 vs 15; n=18: 36 vs 45")
for name, adj in (("C_10 + {0,5}", cycle_adj(10, [(0, 5)])), ("G_2 = C_10 + {0,5} + {1,6}", Gk_adj(2))):
    gt = gamma_t(adj)
    out.check(num_edges(adj) > F1(10) and gt == 6 and has_npl_signature_search(adj) is None,
              f"{name}: Hamiltonian, {num_edges(adj)} edges > {F1(10)}, gamma_t = {gt} > 5, no NPL (signature search)")

out("== (3) Figure 6 of [AFH], as we read the drawing")
# Rows of the drawing: T (top, 4 vertices), U (upper middle, 5), L (lower middle, 5), Bt (bottom, 4).
names = ['U0', 'T1', 'U1', 'T2', 'U2', 'T3', 'U3', 'T4', 'U4', 'L4', 'B4', 'L3', 'B3', 'L2', 'B2', 'L1', 'B1', 'L0']
idx = {x: i for i, x in enumerate(names)}
hexagon_edges = [('U0', 'T1'), ('T1', 'U1'), ('U1', 'L1'), ('L1', 'B1'), ('B1', 'L0'), ('L0', 'U0'),
                 ('U1', 'T2'), ('T2', 'U2'), ('U2', 'L2'), ('L2', 'B2'), ('B2', 'L1'),
                 ('U2', 'T3'), ('T3', 'U3'), ('U3', 'L3'), ('L3', 'B3'), ('B3', 'L2'),
                 ('U3', 'T4'), ('T4', 'U4'), ('U4', 'L4'), ('L4', 'B4'), ('B4', 'L3')]
diagonals = [('B1', 'T2'), ('B2', 'T3'), ('B3', 'T4')]
n6 = 18
adj6 = [set() for _ in range(n6)]
for a, b in hexagon_edges + diagonals:
    adj6[idx[a]].add(idx[b]); adj6[idx[b]].add(idx[a])
E6 = num_edges(adj6)
out.check(E6 == 24 and len(hexagon_edges) == 21, "18 vertices, 21 hexagon-chain edges + 3 diagonals = 24 edges = n + n/3")
out.check(is_ham_order(adj6, list(range(n6))), "the outer boundary U0 T1 U1 T2 ... L1 B1 L0 is a Hamiltonian cycle")
chords6 = [tuple(sorted((idx[a], idx[b]))) for a, b in [('U1', 'L1'), ('U2', 'L2'), ('U3', 'L3')] + diagonals]
out("  chords along this cycle:", chords6, " forward lengths:", [fwd(n6, a, b) for a, b in chords6])
out.check(adj6 == cycle_adj(n6, chords6) and all(fwd(n6, a, b) % 4 == 1 for a, b in chords6),
          "graph = C_18 + 6 chords, all of forward length = 1 (mod 4)")
E_, O_ = [v for v in range(n6) if v % 2 == 0], [v for v in range(n6) if v % 2]
t1, t2 = cover_number(adj6, E_, O_), cover_number(adj6, O_, E_)
out.check(t1 + t2 == 10 and not exists_tds_of_size(adj6, 9), f"gamma_t = {t1}+{t2} = 10 > 9: not NP (Lemma 2.6); G_4 has {num_edges(Gk_adj(4))} edges")
out.check(isomorphic(adj6, Gk_adj(4)) is None, "Figure 6 is not isomorphic to G_4 (different edge counts)")
# maximality: every graph obtained from Figure 6 by adding one edge has an explicit, verified NPL
rng = random.Random(6)
nonedges = [(a, b) for a in range(n6) for b in range(a + 1, n6) if b not in adj6[a]]
found = 0
for a, b in nonedges:
    adj = [set(s) for s in adj6]
    adj[a].add(b); adj[b].add(a)
    lab = find_npl_local(adj, rng)
    if lab is not None and is_npl(adj, lab):
        found += 1
out.check(len(nonedges) == 129 and found == 129,
          f"edge-maximal: each of the {len(nonedges)} graphs (Figure 6) + e has a verified NPL ({found} found by local search)")

out("== (4) Figure 11 of [AFH]: the three Hamiltonian graphs of order 10, as we read the drawing")


def from_edges(vs, es):
    ix = {x: i for i, x in enumerate(vs)}
    a = [set() for _ in vs]
    for x, y in es:
        a[ix[x]].add(ix[y]); a[ix[y]].add(ix[x])
    return a


V = list('abcdefghij')
figure8 = from_edges(V, [('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'e'), ('e', 'f'), ('f', 'g'), ('g', 'h'), ('h', 'i'), ('i', 'j'), ('j', 'a')])
twohex = from_edges(V, [('a', 'b'), ('a', 'c'), ('b', 'd'), ('c', 'e'), ('d', 'f'), ('e', 'f'), ('e', 'g'), ('f', 'h'), ('g', 'i'), ('h', 'j'), ('i', 'j')])
pentX = from_edges(V, [('a', 'b'), ('a', 'c'), ('b', 'd'), ('c', 'e'), ('d', 'f'), ('e', 'g'), ('d', 'g'), ('e', 'f'),
                       ('f', 'h'), ('g', 'i'), ('h', 'j'), ('i', 'j')])
out.check(isomorphic(figure8, cycle_adj(10)) is not None, "row 2, panel 6 (figure-eight drawing) is C_10")
out.check(isomorphic(twohex, cycle_adj(10, [(0, 5)])) is not None, "row 3, panel 1 (two hexagons sharing an edge) is C_10 + {0,5}, 11 edges")
out.check(isomorphic(pentX, Gk_adj(2)) is not None, "row 2, panel 5 (two pentagon arcs joined by two verticals and a cross) is G_2, 12 edges")
pentX_de = [set(s) for s in pentX]
pentX_de[3].add(4); pentX_de[4].add(3)
lab = has_npl_signature_search(pentX_de)
out.check(lab is not None, "if the panel also had the edge d-e, the graph would be NP (so the reading without d-e is the consistent one)")
# computed: non-NP Hamiltonian graphs of order 10 = C_10 + chord sets of length-5 chords that are non-NP
ch10 = good_chords(10)
classes = []
for r in range(len(ch10) + 1):
    for S in itertools.combinations(ch10, r):
        adj = cycle_adj(10, list(S))
        if not exists_tds_of_size(adj, 5):          # not NP by Lemma 2.6
            if not any(isomorphic(adj, c) for c in classes):
                classes.append(adj)
        else:
            assert has_npl_signature_search(adj) is not None
out.check(len(classes) == 3 and sorted(num_edges(c) for c in classes) == [10, 11, 12],
          "computed: exactly three non-NP Hamiltonian graphs of order 10 up to isomorphism (10, 11, 12 edges)")
if not HAVE_SOURCES:
    out("NOTE: part (1) was skipped, so the line below covers parts (2)-(4) only")
out.close()
