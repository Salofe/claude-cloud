import sys, os
D = os.path.dirname(os.path.abspath(__file__))
def rd(f): return open(os.path.join(D, f)).read()

def prod(xs, sep=' * '):
    return sep.join(xs)

def mulpos(vs):
    e = '(by omega)'
    for _ in vs[1:]:
        e = 'Nat.mul_pos (%s) (by omega)' % e if e != '(by omega)' else 'Nat.mul_pos (by omega) (by omega)'
    return e

def level(k):
    a = ['a%d' % i for i in range(1, k + 1)]
    L = []
    L.append('def upw1052_L%d (P m N D : ℕ) : Bool := upw1052_lev %d upw1052_L%d P m N D\n' % (k, k, k - 1))
    hyps = ' '.join(a)
    ords = ' '.join('(o%d : a%d < a%d)' % (i, i, i + 1) for i in range(1, k))
    cops = ' '.join('(c%d : Nat.Coprime a%d (%s))' % (i, i, prod(['P'] + a[:i - 1])) for i in range(1, k + 1))
    cops = cops.replace('(c1 : Nat.Coprime a1 (P))', '(c1 : Nat.Coprime a1 P)')
    ws = ' '.join('(w%d : upw1052_pt a%d)' % (i, i) for i in range(1, k + 1))
    R1 = prod(['(1 + %s)' % x for x in a[1:]])
    R0 = prod(a[1:])
    L.append('theorem upw1052_L%d_sound (P m N D : ℕ) (hL : upw1052_L%d P m N D = true)\n' % (k, k))
    L.append('    (hm : 1 ≤ m) (hD : 0 < D) (%s : ℕ) (hm1 : m ≤ a1) %s\n' % (hyps, ords))
    L.append('    %s\n    %s\n' % (cops, ws))
    L.append('    (heq : (1 + a1) * (%s) * D = N * a1 * (%s)) : False := by\n' % (R1, R0))
    L.append('  have hQ : 0 < %s := %s\n' % (R0, mulpos(a[1:])))
    X = 'upw1052_one a1 a2 o1.le'
    for i in range(3, k + 1):
        X = 'upw1052_pm a1 _ _ _ _ %d 1 (%s) (upw1052_one a1 a%d (by omega))' % (i - 2, X, i)
    L.append('  have hPQ : %s * a1 ^ %d ≤ (1 + a1) ^ %d * (%s) :=\n    %s\n' % (R1, k - 1, k - 1, R0, X))
    L.append('  have hb : N * a1 ^ %d ≤ (a1 + 1) ^ %d * D := upw1052_key %d a1 N D _ _ hQ heq hPQ\n' % (k, k, k - 1))
    Y = '(by omega)'
    for _ in a[2:]:
        Y = 'Nat.mul_lt_mul\'\' (%s) (by omega)' % Y if Y != '(by omega)' else "Nat.mul_lt_mul'' (by omega) (by omega)"
    L.append('  have hlt : %s < %s := %s\n' % (R0, R1, Y))
    L.append('  have hs := upw1052_strict a1 N D _ _ hD hlt heq\n')
    # coprime of R0 with P * a1
    def red(i):
        if i == 2: return 'c2'
        return '(Nat.Coprime.coprime_dvd_right (⟨%s, by ring⟩ : P * a1 ∣ %s) c%d)' % (prod(a[1:i - 1]), prod(['P'] + a[:i - 1]), i)
    Z = red(2)
    for i in range(3, k + 1):
        Z = '(Nat.Coprime.mul_left %s %s)' % (Z, red(i))
    L.append('  have hcR : Nat.Coprime (%s) (P * a1) := %s\n' % (R0, Z))
    L.append('  have hf := upw1052_lev_sound %d upw1052_L%d P m N D hL hm hD a1 hm1 hb c1 hs (%s) (%s)\n' % (k, k - 1, R0, R1))
    L.append('    (by rw [← heq]; ring) hcR\n')
    R1n = prod(['(1 + %s)' % x for x in a[2:]])
    R0n = prod(a[2:])
    L.append('  exact upw1052_L%d_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) %s %s\n' % (k - 1, ' '.join(a[1:]), ' '.join('o%d' % i for i in range(1, k))))
    L.append('    %s %s\n' % (' '.join('c%d' % i for i in range(2, k + 1)), ' '.join('w%d' % i for i in range(2, k + 1))))
    L.append('    (by rw [show N * a1 * a2 * (%s) = N * a1 * (%s) by ring, ← heq]; ring)\n\n' % (R0n, R0))
    return ''.join(L)

def sorted_thm(k):
    a = ['a%d' % i for i in range(1, k + 1)]
    L = []
    L.append('theorem upw1052_sorted%d (%s : ℕ) (ha : 2 ≤ a1) %s\n' % (k, ' '.join(a), ' '.join('(o%d : a%d < a%d)' % (i, i, i + 1) for i in range(1, k))))
    L.append('    %s\n' % ' '.join('(c%d_%d : Nat.Coprime a%d a%d)' % (j, i, i, j) for j in range(1, k + 1) for i in range(j + 1, k + 1)))
    L.append('    %s\n' % ' '.join('(w%d : upw1052_pt a%d)' % (i, i) for i in range(1, k + 1)))
    L.append('    (h : %s = 2 * (%s)) : False :=\n' % (prod(['(1 + %s)' % x for x in a]), prod(a)))
    cs = []
    for i in range(1, k + 1):
        e = '(Nat.coprime_one_right a%d)' % i
        for j in range(1, i):
            e = '(%s.mul_right c%d_%d)' % (e, j, i)
        cs.append(e)
    L.append('  upw1052_L%d_sound 1 2 2 1 upw1052_L%d_true (by omega) (by omega) %s ha %s\n' % (k, k, ' '.join(a), ' '.join('o%d' % i for i in range(1, k))))
    L.append('    %s\n' % '\n    '.join(cs))
    L.append('    %s\n' % ' '.join('w%d' % i for i in range(1, k + 1)))
    L.append('    (by rw [show 2 * a1 * (%s) = 2 * (%s) by ring, ← h]; ring)\n\n' % (prod(a[1:]), prod(a)))
    return ''.join(L)

names = {6: 'six', 7: 'seven', 8: 'eight'}
fin = {6: 'six', 7: 'seven', 8: 'eight'}
def main_thm(k):
    L = []
    L.append('theorem upw1052_%s : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ %d := by\n' % (names[k], k))
    L.append('  intro n hn hc\n')
    L.append('  obtain ⟨f, hmono, hge, hcop, hpt, hprod⟩ := upw1052_parts n hn %d hc\n' % k)
    L.append('  rw [Fin.prod_univ_%s, Fin.prod_univ_%s] at hprod\n' % (fin[k], fin[k]))
    args = ' '.join('(f %d)' % i for i in range(k))
    L.append('  exact upw1052_sorted%d %s (hge 0)\n' % (k, args))
    L.append('    %s\n' % ' '.join('(hmono (by decide : (%d : Fin %d) < %d))' % (i, k, i + 1) for i in range(k - 1)))
    L.append('    %s\n' % ' '.join('(hcop %d %d (by decide))' % (i, j) for j in range(k) for i in range(j + 1, k)))
    L.append('    %s\n' % ' '.join('(hpt %d)' % i for i in range(k)))
    L.append('    hprod\n\n')
    return ''.join(L)

def build(ks, target_mod, target, final_expr, title):
    K = max(ks)
    out = []
    out.append('import %s\nimport Mathlib\n\n' % target_mod)
    out.append(title)
    out.append('namespace OMA.Helpers\n\n')
    out.append(rd('base1.lean') + '\n' + rd('base2.lean') + '\n' + rd('mid.lean') + '\n')
    for k in range(3, K + 1):
        out.append(level(k))
    for k in ks:
        out.append('theorem upw1052_L%d_true : upw1052_L%d 1 2 2 1 = true := by decide +kernel\n\n' % (k, k))
    for k in ks:
        out.append(sorted_thm(k))
    out.append(rd('base3.lean') + '\n' + rd('tail.lean') + '\n')
    for k in ks:
        out.append(main_thm(k))
    out.append('end OMA.Helpers\n\n')
    out.append('theorem OMA.solution : %s.H1 := %s\n' % (target, final_expr))
    return ''.join(out)

if __name__ == '__main__':
    pass
