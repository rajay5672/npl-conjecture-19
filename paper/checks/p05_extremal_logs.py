"""Check p05: the tables and run statistics of Sections 3, 5 and 7 of main.tex against the logs.

Sources: ../../verify/*.log (DFS, F-family, CEGAR/MaxSAT, Glucose re-checks, family), the independent
recomputation p06_extremal_recompute.log, and p01/p07 logs.  Every table between
'% CHECK-TABLE: <name>' and '% END-CHECK-TABLE' in main.tex is parsed and compared.
The CEGAR witnesses in the logs are re-checked here (good chords, gamma_t = n/2 + 1 by Lemma 2.8).
"""
import re
from fractions import Fraction
from npl_lib import *

out = Tee(__file__)
VER = os.path.join(NPL, 'verify')
main = open(os.path.join(PAPER, 'main.tex'), encoding='utf-8').read()
rd = lambda f: open(os.path.join(VER, f), encoding='utf-8', errors='replace').read()


def table(name):
    m = re.search(r'% CHECK-TABLE: ' + name + r'\b.*?\n(.*?)% END-CHECK-TABLE', main, flags=re.S)
    assert m, name
    rows = []
    for line in m.group(1).split('\n'):
        line = line.strip()
        if not line or line.startswith('\\begin') or line.startswith('\\end') or line.startswith('$'):
            continue
        line = line.rstrip('\\').strip()
        rows.append([c.strip() for c in line.split('&')])
    return rows


def num(x):
    return float(x.split()[0])


# ---------------------------------------------------------------- parse logs
dfs = {}
for n in (6, 10, 14, 18, 22):
    t = rd(f'dfs_{n}.log')
    m = re.search(r'nonNP sets per size=\[([^\]]*)\] total=(\d+) SAT calls=(\d+) time=([\d.]+)s', t)
    mx = re.search(r'max chords in a non-NP set = (\d+)\s+-> max edges of non-NP Hamiltonian graph = (\d+); formula n\+\(n\^2-36\)/32 = (\d+); number of maximum sets \(labelled\) = (\d+)', t)
    dfs[n] = dict(levels=[int(x) for x in m.group(1).split(',')], total=int(m.group(2)), sat=int(m.group(3)),
                  time=float(m.group(4)), mxc=int(mx.group(1)), mxe=int(mx.group(2)), formula=int(mx.group(3)),
                  nbest=int(mx.group(4)),
                  ncls=int(re.search(r'up to rotation/reflection: (\d+)', t).group(1)),
                  gk='G_k is among the maximum sets: True' in t,
                  iff=int(re.search(r'counterexamples to the iff\): (\d+)', t).group(1)),
                  workers=re.search(r'\((\d+) workers\)', t))
par18 = rd('dfs_par_18.log')
cg = {}
for n in (10, 14, 18, 22, 26, 30, 34):
    t = rd(f'cegar_{n}.log')
    m = re.search(r'good chords=(\d+), dominator rows=(\d+); CEGAR iterations=(\d+), labellings used=(\d+), non-NP sets with gamma_t<=n/2 found=(\d+)\s+\[([\d.]+)s\]', t)
    m2 = re.search(r'max \|S\| with gamma_t > n/2 = (\d+) -> max edges = (\d+); formula n\+\(n\^2-36\)/32 = (\d+); witness gamma_t=(\d+) SAT-NP=(\w+)\s+\[([\d.]+)s\]', t)
    w = eval(re.search(r'witness: (\[.*\])', t).group(1))
    cg[n] = dict(N=int(m.group(1)), rows=int(m.group(2)), it=int(m.group(3)), labs=int(m.group(4)), bad=int(m.group(5)),
                 time=float(m.group(6)), mx=int(m2.group(1)), mxe=int(m2.group(2)), formula=int(m2.group(3)),
                 wgt=int(m2.group(4)), wnp=m2.group(5), mtime=float(m2.group(6)), witness=w)
cert = {}
for n in (22, 26, 30):
    t = rd(f'cert_{n}.log')
    a = re.search(r'\(a\) (\d+) random sets outside Omega, not certified by a saved labelling: (\d+)', t)
    b = re.findall(r'\(b\) exists S with gamma_t>n/2 and \|S\| >= (\d+): (\w+) \(expected (\w+)\)', t)
    cert[n] = dict(samples=int(a.group(1)), fails=int(a.group(2)), b=[(int(x), y, z) for x, y, z in b])
Ft = rd('F_10_22.log')
F = {}
for m in re.finditer(r'n=(\d+) k=\d+: good chords=(\d+); dominator rows=(\d+); \|F\| up to symmetry=(\d+) \(sizes (\[[^\]]*\])\); F members that are NOT NP: (\d+).*?\n\s+max \|Omega set\| = (\d+) -> max edges non-NP Hamiltonian = (\d+); formula n\+\(n\^2-36\)/32 = (\d+); witness gamma_t=(\d+) \(n/2=(\d+)\), witness SAT-NP=(\w+)\n\s+optimal sets enumerated \(labelled, cap 300\) = (\d+); up to symmetry = (\d+); G_k among them: (\w+)', Ft):
    n = int(m.group(1))
    F[n] = dict(N=int(m.group(2)), rows=int(m.group(3)), F=int(m.group(4)), bad=int(m.group(6)), mx=int(m.group(7)),
                mxe=int(m.group(8)), wgt=int(m.group(10)), wnp=m.group(12), nbest=int(m.group(13)), ncls=int(m.group(14)),
                gk=m.group(15) == 'True')
p06 = open(os.path.join(HERE, 'p06_extremal_recompute.log'), encoding='utf-8').read()
P6 = {}
for m in re.finditer(r'n=(\d+) k=\d+: good chords=(\d+), rows=(\d+), \|Omega\| by size=(\[[^\]]*\]), \|Omega\|=(\d+), extension tests=(\d+).*?\n\s+max chords=(\d+), max edges=(\d+), formula n\+\(n\^2-36\)/32=(\d+), maximum sets: (\d+) labelled, (\d+) up to rotation/reflection, G_k among them: (\w+)', p06):
    n = int(m.group(1))
    P6[n] = dict(N=int(m.group(2)), rows=int(m.group(3)), levels=eval(m.group(4)), total=int(m.group(5)), tests=int(m.group(6)),
                 mx=int(m.group(7)), mxe=int(m.group(8)), nbest=int(m.group(10)), ncls=int(m.group(11)), gk=m.group(12) == 'True')
out.check('ALL OK' in p06, "p06 log ends with ALL OK")

out("== logs: internal consistency")
for n in dfs:
    d = dfs[n]; k = (n - 2) // 4
    out.check(sum(d['levels']) == d['total'] and d['mxe'] == n + d['mxc'] == d['formula'] == n + (n * n - 36) // 32 and d['gk'] and d['iff'] == 0,
              f"dfs_{n}: levels sum to {d['total']}, max edges {d['mxe']} = formula, G_k optimal, 0 iff-failures")
    out.check(n in P6 and P6[n]['levels'] == d['levels'] and P6[n]['tests'] == d['sat'] and P6[n]['mx'] == d['mxc']
              and P6[n]['nbest'] == d['nbest'] and P6[n]['ncls'] == d['ncls'] and P6[n]['gk'],
              f"n={n}: p06 (no SAT) reproduces level counts {d['levels'][:4]}..., {d['sat']} extension tests, maxima {d['nbest']}/{d['ncls']}")
out.check(re.search(r'total=12523 SAT calls=47597 time=3\.2s \(4 workers\)', par18) is not None, "dfs_par_18: same counts, 3.2 s on 4 workers")
out.check(dfs[22]['workers'] is not None and dfs[22]['workers'].group(1) == '8', "dfs_22 used 8 workers")
for n in cg:
    c = cg[n]; k = (n - 2) // 4
    out.check(c['N'] == n * (n - 6) // 8 and c['mx'] == (k - 1) * (k + 2) // 2 and c['mxe'] == n + c['mx'] == c['formula']
              and c['bad'] == 0 and c['wgt'] == 2 * k + 2 and c['wnp'] == 'False' and c['labs'] == c['it'] - 1
              and len(c['witness']) == c['mx'],
              f"cegar_{n}: {c['N']} good chords, max |S| = {c['mx']} = (k-1)(k+2)/2, witness gamma_t = {c['wgt']}, labellings = iterations - 1")
    gc = set(good_chords(n))
    W = [tuple(sorted(e)) for e in c['witness']]
    adj = cycle_adj(n, W)
    E_, O_ = [v for v in range(n) if v % 2 == 0], [v for v in range(n) if v % 2]
    if n <= 26:
        tE, tO = cover_number(adj, E_, O_), cover_number(adj, O_, E_)
        out.check(set(W) <= gc and len(set(W)) == len(W) and tE == tO == k + 1,
                  f"   re-check of the witness: {len(W)} distinct good chords, tau_E = tau_O = {k+1}, so gamma_t = {2*k+2}")
    else:
        # cover-number search of size k over C(2k+1, k) subsets per side
        ok = set(W) <= gc and len(set(W)) == len(W)
        for P, Q in ((E_, O_), (O_, E_)):
            qm = sum(1 << q for q in Q)
            nm = [sum(1 << u for u in adj[p]) & qm for p in P]
            ok &= not any(reduce(lambda x, y: x | y, (nm[i] for i in X)) == qm for X in itertools.combinations(range(len(P)), k))
        out.check(ok, f"   re-check of the witness: {len(W)} distinct good chords, no k = {k} vertices of one class dominate the other (gamma_t = {2*k+2})")
for n in (10, 14, 18, 22):
    out.check(cg[n]['rows'] == F[n]['rows'] == P6[n]['rows'], f"n={n}: dominator rows {cg[n]['rows']} agree in CEGAR, F and p06 logs")
for n in cert:
    c = cert[n]; opt = cg[n]['mx']
    out.check(c['samples'] == 3000 and c['fails'] == 0 and c['b'] == [(opt + 1, 'False', 'False'), (opt, 'True', 'True')],
              f"cert_{n}: 3000 random sets outside Omega all certified; Glucose: |S| >= {opt+1} UNSAT, |S| >= {opt} SAT")
out.check([F[n]['F'] for n in (10, 14, 18, 22)] == [1, 3, 27, 220] and all(F[n]['bad'] == 0 and F[n]['gk'] and F[n]['wnp'] == 'False'
          and F[n]['wgt'] == n // 2 + 1 and F[n]['mxe'] == n + (n * n - 36) // 32 for n in F),
          "F-family: 1, 3, 27, 220 sets up to symmetry, none non-NP; maxima = formula; witnesses gamma_t = n/2+1; G_k optimal")
out.check([(F[n]['nbest'], F[n]['ncls']) for n in (10, 14, 18, 22)] == [(dfs[n]['nbest'], dfs[n]['ncls']) for n in (10, 14, 18, 22)],
          "F-family optimal-set counts agree with DFS")

out("== main.tex tables")
tf = table('family')
exp = []
for k in range(1, 9):
    n = 4 * k + 2
    exp.append([str(k), str(n), str(num_edges(Gk_adj(k))), f"{float(Fraction(4*n,3)):.2f}".rstrip('0').rstrip('.')])
out.check(tf == exp, f"Table family: {len(tf)} rows match G_k edge counts and n+n/3")
te = table('extremal')
ok = len(te) == 8
for row in te:
    n, k = int(row[0]), int(row[1])
    ok &= k == (n - 2) // 4 and int(row[2]) == n * (n - 6) // 8 and int(row[4]) == n + (n * n - 36) // 32
    ok &= row[5] == f"{float(Fraction(4*n,3)):.2f}".rstrip('0').rstrip('.')
    mx = int(row[3])
    if n == 6:
        ok &= mx == 6 and dfs[6]['mxe'] == 6 and 'lem:reduction' in row[6]
        continue
    meth = [x.strip() for x in row[6].split(',')]
    ok &= mx == cg[n]['mxe']
    if 'DFS' in meth: ok &= n in dfs and dfs[n]['mxe'] == mx
    if 'F' in meth: ok &= n in F and F[n]['mxe'] == mx
    if 'R' in meth: ok &= n in P6 and P6[n]['mxe'] == mx
    if 'G' in meth: ok &= n in cert
    ok &= ('DFS' in meth) == (n in dfs) and ('F' in meth) == (n in F) and ('R' in meth) == (n in P6) and ('G' in meth) == (n in cert)
    ok &= 'CEGAR' in meth
out.check(ok, "Table extremal: every row agrees with the logs, and the method column lists exactly the runs that exist")
td = table('dfs')
ok = len(td) == 5
for row in td:
    n = int(row[0]); d = dfs[n]
    ok &= int(row[1]) == d['total'] == P6[n]['total'] and int(row[2]) == d['sat'] and int(row[3]) == d['nbest'] and int(row[4]) == d['ncls']
    ok &= abs(num(row[5]) - d['time']) < 1e-9
    ok &= ('8 processes' in row[5]) == (n == 22)
out.check(ok, "Table dfs: counts, SAT calls, maxima and times agree with dfs_*.log and p06")
tc = table('cegar')
ok = len(tc) == 7
for row in tc:
    n = int(row[0]); c = cg[n]
    ok &= [int(row[1]), int(row[2]), int(row[3]), int(row[5])] == [c['rows'], c['it'], c['labs'], c['mx']]
    ok &= abs(num(row[4]) - c['time']) < 1e-9 and abs(num(row[6]) - c['mtime']) < 1e-9
out.check(ok, "Table cegar: rows, iterations, labellings, times and maxima agree with cegar_*.log")

out("== statements in the text")
txt = re.sub(r'\s+', ' ', main)
out.check('$1,3,27,220$ sets up to symmetry' in txt, "text: F-family 1, 3, 27, 220")
out.check('$3000$ random sets outside $\\Omega_n$' in txt, "text: 3000 random sets")
out.check('For $n\\in\\{22,26,30\\}$ the maximum was re-checked' in txt and 'For $n=34$ neither re-check was run' in txt,
          "text: Glucose re-checks for 22, 26, 30 only; none for 34")
out.check('exactly $11$ of them give a graph that is not NP' in txt and dfs[10]['total'] == 11 and P6[10]['total'] == 11
          and dfs[10]['mxe'] == 12, "Remark 5.1: 11 non-NP chord sets for n = 10, at most 12 edges")
out.check('$3.2$\\,s' in txt, "text: n = 18 with 4 processes 3.2 s")
out.check(all(cg[n]['bad'] == 0 for n in cg) and all(dfs[n]['iff'] == 0 for n in dfs) and all(F[n]['bad'] == 0 for n in F),
          "text: no run found a non-NP set with gamma_t <= n/2")
out.close()
