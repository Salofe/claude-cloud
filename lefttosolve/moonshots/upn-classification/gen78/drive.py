import sys, re
sys.path.insert(0, '.')
import gen
N3 = 'Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2'
def san(r): return re.sub(r'[^A-Za-z0-9]', '_', r)
files = {
 1: (N3 + '.R2.H2.R1', [7], 'seven'),
 2: (N3 + '.R1.H2.R2', [6, 7], 'r67'),
 3: (N3 + '.R1.H2.R1.H2.R1', [7], 'seven'),
 4: (N3 + '.R2.H2.R2', [7, 8], 'r78'),
 5: (N3 + '.R1.H2.R3', [6, 7, 8], 'r678'),
 6: (N3 + '.R1.H2.R1.H2.R2', [7, 8], 'r78'),
}
titles = {
 'seven': 'no unitary perfect number has exactly seven distinct prime factors',
 'r67': 'no unitary perfect number has six or seven distinct prime factors',
 'r78': 'no unitary perfect number has seven or eight distinct prime factors',
 'r678': 'no unitary perfect number has six, seven or eight distinct prime factors',
}
def final(kind, ks):
    if kind == 'seven': return 'OMA.Helpers.upw1052_seven'
    lo, hi = ks[0], ks[-1]
    cases = ' | '.join(['h%d' % k for k in ks])
    body = 'fun n hn h1 h2 => by\n'
    body += '  rcases (show %s by omega) with %s\n' % (' ∨ '.join('n.primeFactors.card = %d' % k for k in ks), cases)
    for k in ks:
        body += '  · exact OMA.Helpers.upw1052_%s n hn h%d\n' % (gen.names[k], k)
    return body
for i in [int(x) for x in sys.argv[1].split(',')]:
    rid, ks, kind = files[i]
    title = '/-!\n# Unitary perfect numbers: %s\n\nThe unitary parts `q = p ^ e` of a unitary perfect number are pairwise coprime, at least `2`,\nand satisfy `∏ (1 + q) = 2 ∏ q`. A certified kernel enumeration of the sorted parts, pruned by\ncoprimality, by a valuation rule (a chosen part is coprime to the remaining ones, so the\nreduced denominator of the running ratio must be coprime to the chosen parts), and by the fact\nthat the single even part is a power of `2`, shows that no solution exists.\n-/\n\n' % titles[kind]
    s = gen.build(ks, 'OMAReductions.R_' + san(rid), 'OMA.R_' + san(rid), final(kind, ks), title)
    path = '/root/oma/proofs/%s.H1.lean' % rid
    open(path, 'w').write(s)
    print(path)
