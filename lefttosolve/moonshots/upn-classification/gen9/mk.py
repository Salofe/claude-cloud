# build proof files: python3 -I mk.py <rid> <kind: ne9|r89> <out> [--nodecide]
import sys, re
rid, kind, out = sys.argv[1], sys.argv[2], sys.argv[3]
nod = '--nodecide' in sys.argv
san = re.sub(r'[^A-Za-z0-9]', '_', rid)
core = open(__file__.rsplit('/',1)[0] + '/core.lean').read()
if nod:
    core = core.replace(':= by decide +kernel\n\ntheorem upy_chk9', ':= by sorry\n\ntheorem upy_chk9')
    core = core.replace('upy_chk 9 1 2 1 = true := by decide +kernel', 'upy_chk 9 1 2 1 = true := by sorry')
    core = core.replace('upy_chk 8 1 2 1 = true := by decide +kernel', 'upy_chk 8 1 2 1 = true := by sorry')
s = 'import OMAReductions.R_%s\nimport Mathlib\n' % san + core
if kind == 'ne9':
    s += '\ntheorem OMA.solution : OMA.R_%s.H1 := OMA.Helpers.upy_nine\n' % san
else:
    s += ('\ntheorem OMA.solution : OMA.R_%s.H1 := fun n hn h8 h9 => by\n'
          '  rcases (show n.primeFactors.card = 8 \\/ n.primeFactors.card = 9 by omega) with h | h\n'
          '  · exact OMA.Helpers.upy_eight n hn h\n'
          '  · exact OMA.Helpers.upy_nine n hn h\n') % san
open(out, 'w').write(s)
