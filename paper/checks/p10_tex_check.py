"""Check p10: structural sanity of main.tex, checked without a TeX engine.

Verbatim blocks are removed first (the Lean code contains % and other special characters).
Checks: balanced braces; environments nest and close; $ balanced per paragraph; \\( \\) \\[ \\] and
\\left \\right counts; no duplicate labels; every \\ref/\\eqref target has a \\label; \\cite keys ==
\\bibitem keys; every non-ASCII character lies inside a verbatim block and is declared with
\\DeclareUnicodeCharacter (via the \\npluni macro); verbatim lines are at most 74 characters (footnotesize, amsart 11pt);
each theorem-like environment is listed with its number as LaTeX would assign it (shared counter,
reset by section), so that the numbers quoted in the check scripts can be compared; rough length.
"""
import re
from npl_lib import Tee, PAPER, os

out = Tee(__file__)
src = open(os.path.join(PAPER, 'main.tex'), encoding='utf-8').read()

verb = re.findall(r'\\begin\{verbatim\}(.*?)\\end\{verbatim\}', src, flags=re.S)
nov = re.sub(r'\\begin\{verbatim\}.*?\\end\{verbatim\}', r'\\begin{verbatim}\\end{verbatim}', src, flags=re.S)
lines = []
for ln in nov.split('\n'):
    m = re.search(r'(?<!\\)%', ln)
    lines.append(ln[:m.start()] if m else ln)
body = '\n'.join(lines)
clean = re.sub(r'\\[{}$%&#_]', '', body)

depth, okb = 0, True
for i, ch in enumerate(clean):
    if ch == '{':
        depth += 1
    elif ch == '}':
        depth -= 1
        if depth < 0:
            okb = False
            out(f"  unmatched }} near {clean[max(0, i - 60):i + 1]!r}")
            depth = 0
out.check(okb and depth == 0, f"braces balanced (final depth {depth})")

stack, oke = [], True
for m in re.finditer(r'\\(begin|end)\{([^}]*)\}', clean):
    kind, env = m.group(1), m.group(2)
    if kind == 'begin':
        stack.append(env)
    elif not stack or stack[-1] != env:
        oke = False
        out(f"  \\end{{{env}}} does not match {stack[-1] if stack else None}")
    else:
        stack.pop()
out.check(oke and not stack, f"environments nest and close (left open: {stack})")

bad = [p[:100] for p in re.split(r'\n\s*\n', clean) if p.count('$') % 2]
out.check(not bad, f"$ balanced in every paragraph {bad}")
okd = True
for a, b in ((r'\\\(', r'\\\)'), (r'\\\[', r'\\\]'), (r'\\left[^a-zA-Z]', r'\\right[^a-zA-Z]')):
    na, nb = len(re.findall(a, clean)), len(re.findall(b, clean))
    if na != nb:
        okd = False
        out(f"  {a}: {na} vs {b}: {nb}")
out.check(okd, "\\( \\), \\[ \\], \\left \\right counts match")

labels = re.findall(r'\\label\{([^}]*)\}', clean)
dups = {l for l in labels if labels.count(l) > 1}
refs = set(re.findall(r'\\(?:eq)?ref\{([^}]*)\}', clean))
out.check(not dups and not (refs - set(labels)), f"labels unique, all {len(refs)} referenced labels exist (missing: {refs - set(labels)}, dups: {dups})")
unused = set(labels) - refs
out(f"  labels never referenced (harmless): {sorted(unused)}")

cites = set()
for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', clean):
    cites |= {k.strip() for k in m.group(1).split(',')}
bibs = re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]*)\}', clean)
out.check(cites == set(bibs) and len(bibs) == len(set(bibs)), f"{len(cites)} cited keys == {len(bibs)} bibitems "
          f"(cited only: {cites - set(bibs)}, never cited: {set(bibs) - cites})")

declared = {int(h, 16) for h in re.findall(r'\\(?:DeclareUnicodeCharacter|npluni)\{([0-9A-Fa-f]+)\}', src)}
outside = sorted({hex(ord(ch)) for ch in nov if ord(ch) > 127})
inside = sorted({ord(ch) for b in verb for ch in b if ord(ch) > 127})
out.check(not outside, f"no non-ASCII characters outside verbatim blocks {outside}")
out.check(set(inside) <= declared, f"non-ASCII characters in verbatim {[chr(c) + ' ' + hex(c) for c in inside]} are all declared "
          f"(undeclared: {[hex(c) for c in set(inside) - declared]})")
longest = max((len(l) for b in verb for l in b.split('\n')), default=0)
out.check(longest <= 74, f"longest verbatim line has {longest} characters (<= 74)")

out("== numbering of theorem-like environments (shared counter, reset by section)")
shared = ['theorem', 'proposition', 'lemma', 'corollary', 'conjecture', 'question', 'compresult', 'definition', 'remark']
sec, cnt = 0, 0
for m in re.finditer(r'\\section\{|\\begin\{(\w+)\}(\[[^\]]*\])?', body):
    if m.group(0).startswith('\\section'):
        sec += 1; cnt = 0
        continue
    env = m.group(1)
    if env in shared:
        cnt += 1
        lab = re.search(r'\\label\{([^}]*)\}', body[m.end():m.end() + 400])
        out(f"  {env} {sec}.{cnt}  {lab.group(1) if lab else ''}")
tabs = re.findall(r'\\label\{(tab:[^}]*)\}', body)
out(f"  tables in order: {tabs}")

out("  TODO markers:", len(re.findall(r'TODO', src)))
text = re.sub(r'\\begin\{verbatim\}.*?\\end\{verbatim\}', ' ', src, flags=re.S)
text = re.sub(r'\\[a-zA-Z]+', ' ', text)
words = len(re.findall(r'[A-Za-z]{2,}', text))
out(f"  source: {len(src)} characters, ~{words} words; rough estimate {words / 450:.0f} pages of text in amsart 11pt "
    f"plus tables and code")
out.close()
