# Build a Lean test file: the definitions of a research file (everything before the final
# theorem's docstring) followed by test commands from a separate file.
import sys, re
src, tests, out = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(src, encoding='utf-8').read()
i = text.rindex('\ntheorem ')
j = text.rindex('/--', 0, i)
body = text[:j]
open(out, 'w', encoding='utf-8').write(body + '\n' + open(tests, encoding='utf-8').read())
print('wrote', out)
