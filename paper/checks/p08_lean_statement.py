"""Check p08: the Lean material quoted in Section 6 (and Remark 7.6) of main.tex, against the files in lean/.

(1) Every paragraph of every verbatim block in main.tex occurs in the Lean files, up to whitespace
    (blocks from Section 6 in lean/npl_conj19_full_proof.lean; the npl_extremal_upper block in
    lean/conjecture_extremal_statement.lean).
(2) The code (comments and docstrings removed) of IsNPLabelling, IsNeighborhoodPrime and
    IsHamiltonianOrder is identical in both Lean files; Gk and its instance occur only in the proof file.
(3) npl_conj19_full_proof.lean has no sorry, native_decide, admit or axiom declaration; it sets
    maxHeartbeats 1000000 exactly once, inside section NPL_Gk_not_np; it has the helper lemmas named in
    Remark 4.2; conjecture_extremal_statement.lean contains sorry and says it is an open conjecture.
(4) lean/VERIFICATION.txt and the p09 re-check log record the three axiom lists and the SHA-256 of the
    current proof file; p09 shows exit code 0, no error, no 'declaration uses sorry', and the number of
    warnings and the wall time that main.tex states.
(5) verify/lean_tests.log: the #eval tests of the definitions give the expected answers and agree
    with the Python construction of G_k.
(6) main.tex states toolchain v4.33.1 and the Mathlib commit; both are compared with lean/lean-toolchain,
    lean/lakefile.toml and lean/VERIFICATION.txt.
"""
import hashlib
import re
from npl_lib import *

out = Tee(__file__)
LEAN = os.path.join(NPL, 'lean')
main = open(os.path.join(PAPER, 'main.tex'), encoding='utf-8').read()
rdl = lambda p: open(p, encoding='utf-8').read()
full = rdl(os.path.join(LEAN, 'npl_conj19_full_proof.lean'))
conj = rdl(os.path.join(LEAN, 'conjecture_extremal_statement.lean'))
ws = lambda s: re.sub(r'\s+', ' ', s).strip()
AXIOM_LINE = "'{}' depends on axioms: [propext, Classical.choice, Quot.sound]"
MAIN_THMS = ('Gk_not_neighborhoodPrime', 'Gk_hamiltonian_and_edge_count', 'npl_conj19_false')


def strip_comments(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return '\n'.join(re.sub(r'--.*', '', l) for l in s.split('\n'))


out("== (1) verbatim blocks")
blocks = re.findall(r'\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}', main, flags=re.S)
out(f"  {len(blocks)} verbatim blocks in main.tex")
nparas = 0
files = [('npl_conj19_full_proof.lean', full), ('conjecture_extremal_statement.lean', conj)]
for b in blocks:
    for para in re.split(r'\n\s*\n', b):
        if not para.strip():
            continue
        nparas += 1
        name = para.split()[1]
        where = [f for f, s in files if ws(para) in ws(strip_comments(s))]
        want = 'conjecture_extremal_statement.lean' if name == 'npl_extremal_upper' else 'npl_conj19_full_proof.lean'
        out.check(want in where, f"'{name}' occurs (up to whitespace) in {where}")
out.check(nparas == 9, f"9 Lean items quoted (4 definitions, 1 instance, 3 theorems, 1 conjecture): {nparas}")

out("== (2) definitions identical across the two files")


def defs(s, names):
    s = strip_comments(s)
    res = {}
    for nm in names:
        m = re.search(r'(^(def|instance) ' + re.escape(nm) + r'.*?)(?=^\S)', s, flags=re.S | re.M)
        res[nm] = ws(m.group(1)) if m else None
    return res


names = ['IsNPLabelling', 'IsNeighborhoodPrime', 'IsHamiltonianOrder', 'Gk', '(k : ℕ) : DecidableRel (Gk k).Adj']
ref = defs(full, names)
out.check(all(ref.values()), "all five definitions found in npl_conj19_full_proof.lean")
d = defs(conj, names)
present = [x for x in names if d[x] is not None]
out.check(present == names[:3] and all(d[x] == ref[x] for x in names[:3]),
          "conjecture_extremal_statement.lean defines IsNPLabelling, IsNeighborhoodPrime, IsHamiltonianOrder, identical to the proof file")

out("== (3) contents of the Lean files")
code = strip_comments(full)
out.check(not re.search(r'\bsorry\b|\bnative_decide\b|\badmit\b|^\s*axiom\b', code, flags=re.M), "proof file: no sorry / native_decide / admit / axiom")
out.check(len(re.findall(r'^set_option maxHeartbeats 1000000$', code, flags=re.M)) == 1 and 'set_option' not in code.replace('set_option maxHeartbeats 1000000', ''),
          "proof file: exactly one set_option, maxHeartbeats 1000000")
sec = code[code.find('section NPL_Gk_not_np'):code.find('end NPL_Gk_not_np')]
out.check('set_option maxHeartbeats 1000000' in sec, "the set_option is inside section NPL_Gk_not_np")
out.check(all(re.search(r'^theorem ' + t + r'\b', code, flags=re.M) for t in MAIN_THMS), "the three main theorems are in the proof file")
out.check('#print axioms' not in code, "the published proof file has no #print axioms lines (they were appended to a copy, see p09)")
helpers = ['_dom', '_evens', '_count', '_coverPQ', '_cover123', '_cover45', '_U', '_W', '_decomp', '_blocksum']
out.check(all(re.search(r'theorem Gk_not_neighborhoodPrime' + h + r'\b', code) for h in helpers), "helper lemmas named in Remark 4.2 exist")
uw = code[code.find('theorem Gk_not_neighborhoodPrime_U'):code.find('theorem Gk_not_neighborhoodPrime_decomp')]
out.check('Nat.find' in uw and 'Nat.findGreatest' in uw, "_U / _W use Nat.find and Nat.findGreatest")
out.check(bool(re.search(r'Even \(f u\)\.val', code)), "the not-NP proof works with Even (f u).val, i.e. odd labels")
out.check(bool(re.search(r'\bsorry\b', strip_comments(conj))) and 'OPEN CONJECTURE, STATEMENT ONLY, NOT PROVED' in conj,
          "conjecture_extremal_statement.lean contains sorry and is marked as an open conjecture, not proved")

out("== (4) recorded results of the Lean run")
h = hashlib.sha256(open(os.path.join(LEAN, 'npl_conj19_full_proof.lean'), 'rb').read()).hexdigest()
ver = rdl(os.path.join(LEAN, 'VERIFICATION.txt'))
p09 = rdl(os.path.join(HERE, 'p09_lean_recheck.log'))
for t in MAIN_THMS:
    out.check(AXIOM_LINE.format(t) in ver and AXIOM_LINE.format(t) in p09, f"VERIFICATION.txt and p09: {t} axioms")
out.check(h in ver and h in p09, f"VERIFICATION.txt and p09 record the SHA-256 of the current proof file ({h[:16]}...)")
nwarn = len(re.findall(r'warning:', p09))
m = re.search(r'# exit code: (\d+); wall time: (\d+) s', p09)
out.check(m is not None and m.group(1) == '0' and not re.search(r'\berror\b', p09) and 'declaration uses' not in p09,
          "p09: exit 0, no errors, no 'declaration uses sorry'")
txt = ws(main)
out.check(m is not None and f'${nwarn}$ linter warnings' in txt and f'${m.group(2)}$\\,s' in txt,
          f"main.tex states {nwarn} warnings and wall time {m.group(2) if m else '?'} s, as in p09")
out.check(f'{nwarn} warnings' in ver, f"VERIFICATION.txt states {nwarn} warnings")

out("== (5) Lean #eval tests of the definitions (verify/lean_tests.log)")
lt = rdl(os.path.join(NPL, 'verify', 'lean_tests.log'))
lines = [l.split('--')[0].strip() for l in lt.split('\n')[3:] if l.strip()]
out.check(lines[0] == '[true, true, true, false, true, true, true, false]', "NP: C3 C4 C5 C6 C7 P4 K2 G1 = T T T F T T T F")
out.check(lines[1] == '[false, true, true, true, true, false]', "IsHamiltonianOrder: P4 C5 C6 G1 K2 C1 = F T T T T F")
out.check(eval(lines[2]) == [sorted(s) for s in Gk_adj(2)], "neighbour lists of Gk 2 = Python G_2")
out.check(eval(lines[3]) == [len(s) for s in Gk_adj(3)], "degrees of Gk 3 = Python G_3")
out.check(eval(lines[4]) == [num_edges(Gk_adj(k)) for k in range(2, 6)], "edge counts of Gk k, k = 2..5")
out.check(lines[6:10] == ['[true, true]', 'true', 'true', 'false'], "identity order Hamiltonian for Gk 2, Gk 3; no 5 / 7 vertex TDS; C8 control")

out("== (6) toolchain and Mathlib revision")
tc = rdl(os.path.join(LEAN, 'lean-toolchain')).strip()
lake = rdl(os.path.join(LEAN, 'lakefile.toml'))
rev = re.search(r'rev = "([0-9a-f]{40})"', lake).group(1)
out(f"  lean/lean-toolchain: {tc}; lean/lakefile.toml mathlib rev: {rev}")
out.check(tc == 'leanprover/lean4:v4.33.1' and tc in main and rev in main and tc in ver and rev in ver,
          "main.tex and VERIFICATION.txt state the toolchain and Mathlib commit of lean/")
out.close()
