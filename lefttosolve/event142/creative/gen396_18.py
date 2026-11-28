#!/usr/bin/env python3
# gen396_18.py -- Lean 4 certificate generator for  Nat.descFactorial n K | Nat.centralBinom n   (Credit: @Salofe)
# usage: python3 gen396_18.py N K OUT.lean [test]
#   K = 18, no 'test': proof file for step Erdos396.erdos_396.R1.H2.R1.H2 (theorem OMA.solution)
#   'test': standalone file (import Mathlib only) with theorem erdos396_test, for trying the pipeline on other (N, K)
# Primality: norm_num below BIG, Lucas certificates (kernel-evaluated modular powers) above.
import sys, math, random
sys.setrecursionlimit(10000)
BIG = 20000000
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1,n); y = random.randrange(n); r = 1; q = 1; g = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y*y+c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(256, r-k)):
                    y = (y*y+c) % n; q = q*abs(x-y) % n
                g = math.gcd(q, n); k += 256
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys*ys+c) % n; g = math.gcd(abs(x-ys), n)
        if g != n: return g
def factor(n):
    out = {}
    p = 2
    while p < 3000 and p*p <= n:
        while n % p == 0: out[p] = out.get(p,0)+1; n //= p
        p += 1
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if m == 1: continue
        if is_prime(m): out[m] = out.get(m,0)+1; continue
        d = rho(m); st.append(d); st.append(m//d)
    return out

n = int(sys.argv[1]); K = int(sys.argv[2]); out = sys.argv[3]; test = len(sys.argv) > 4
tot = {}
for i in range(K):
    for p,e in factor(n-i).items(): tot[p] = tot.get(p,0)+e
data = []
for q in sorted(tot):
    e = tot[q]; ts = []; t = 1
    while q**t <= 2*n:
        if q**t <= 2*(n % q**t): ts.append(t)
        t += 1
    if len(ts) < e: sys.exit('NOT A WITNESS: prime %d needs %d carries, has %d' % (q, e, len(ts)))
    data.append((q, e, ts[:e]))
P = 1
for i in range(K): P *= n-i

# primality lemmas (topological order)
order = []; seen = set(); lucas = {}
def need(p):
    if p in seen: return
    seen.add(p)
    if p >= BIG:
        f = factor(p-1)
        for q in f: need(q)
        a = 2
        while not all(pow(a,(p-1)//q,p) != 1 for q in f): a += 1
        assert pow(a,p-1,p) == 1 and p-1 < 2**64
        lucas[p] = (a, sorted(f.items()))
    order.append(p)
for q,_,_ in data: need(q)

L = []; A = L.append
if test:
    A('import Mathlib'); A('')
else:
    A('import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1'); A('import Mathlib'); A('')
    A('-- Step Erdos396.erdos_396.R1.H2.R1.H2: an explicit n with n (n-1) ... (n-17) dividing C(2n, n).')
    A('-- Credit: @Salofe')
A(f'-- Witness n = {n}. By Kummer the exponent of a prime p in C(2n, n) is the number of j with')
A('-- p ^ j <= 2 * (n % p ^ j). The product P of the shifted factors is factored completely; for each prime q')
A('-- of the list, q ^ (e + 1) does not divide P and e explicit carry positions are given.')
A('-- Large primes are certified by the Lucas test (a primitive root and the factorization of q - 1),')
A('-- with modular powers computed by a small binary-exponentiation function evaluated in the kernel.')
A('')
A('namespace OMA.Helpers')
A('')
A('lemma kummer396_carries (p n : ℕ) (hp : p.Prime) :')
A('    padicValNat p ((2 * n).choose n) =')
A('      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by')
A('  haveI : Fact p.Prime := ⟨hp⟩')
A('  have hlog : Nat.log p (2 * n) < 2 * n + 1 :=')
A('    lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_succ_self _)')
A('  rw [padicValNat_choose (by omega : n ≤ 2 * n) hlog]')
A('  have h2 : 2 * n - n = n := by omega')
A('  congr 1')
A('  apply Finset.filter_congr')
A('  intro j _')
A('  rw [h2, two_mul]')
A('')
A('lemma erdos396_carry_cert (p e P n : ℕ) (hp : p.Prime) (hP : P ≠ 0) (hnd : ¬ p ^ (e + 1) ∣ P)')
A('    (ts : Finset ℕ) (hcard : ts.card = e)')
A('    (hts : ∀ t ∈ ts, 1 ≤ t ∧ t < 2 * n + 1 ∧ p ^ t ≤ 2 * (n % p ^ t)) :')
A('    padicValNat p P ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by')
A('  have := Fact.mk hp')
A('  have h1 : padicValNat p P ≤ e := by')
A('    by_contra h')
A('    exact hnd ((padicValNat_dvd_iff_le hP).mpr (by omega))')
A('  have h2 : ts ⊆ (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by')
A('    intro t ht')
A('    obtain ⟨a, b, c⟩ := hts t ht')
A('    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨a, b⟩, c⟩')
A('  calc padicValNat p P ≤ e := h1')
A('    _ = ts.card := hcard.symm')
A('    _ ≤ _ := Finset.card_le_card h2')
A('')
if lucas:
    A('/-- Binary modular exponentiation with fuel: `erdos396_pm m a f e = a ^ e % m` when `e < 2 ^ f`. -/')
    A('def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ')
    A('  | 0, _ => 1 % m')
    A('  | f + 1, e => if e = 0 then 1 % m else')
    A('      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m')
    A('')
    A('lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by')
    A('  intro f')
    A('  induction f with')
    A('  | zero =>')
    A('    intro e he')
    A('    have h0 : e = 0 := by simpa using he')
    A('    subst h0')
    A('    simp [erdos396_pm]')
    A('  | succ f ih =>')
    A('    intro e he')
    A('    have he2 : e / 2 < 2 ^ f := by')
    A('      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring')
    A('      omega')
    A('    by_cases h0 : e = 0')
    A('    · subst h0')
    A('      simp [erdos396_pm]')
    A('    · have hstep : erdos396_pm m a (f + 1) e =')
    A('          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by')
    A('        simp [erdos396_pm, h0]')
    A('      rw [hstep, ih _ he2, ← Nat.pow_mod]')
    A('      by_cases h1 : e % 2 = 1')
    A('      · have hk : e = 2 * (e / 2) + 1 := by omega')
    A('        rw [if_pos h1, Nat.mod_mul_mod]')
    A('        conv_rhs => rw [hk, pow_succ, pow_mul\']')
    A('      · have hk : e = 2 * (e / 2) := by omega')
    A('        rw [if_neg h1, mul_one, Nat.mod_mod]')
    A('        conv_rhs => rw [hk, pow_mul\']')
    A('')
    A('lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)')
    A('    (ha : erdos396_pm p a 64 (p - 1) = 1)')
    A('    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by')
    A('  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1')
    A('  refine lucas_primality p (a : ZMod p) ?_ ?_')
    A('  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by')
    A('      rw [ZMod.natCast_eq_natCast_iff\', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]')
    A('    simpa using h')
    A('  · intro q hq hqd h')
    A('    apply hd q hq hqd')
    A('    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h')
    A('    rw [ZMod.natCast_eq_natCast_iff\', h1] at h3')
    A('    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]')
    A('')
for p in order:
    if p in lucas:
        a, f = lucas[p]
        fac = ' * ('.join(f'{q} ^ {e}' for q,e in f) + ')'*(len(f)-1)
        A(f'lemma erdos396_pr_{p} : Nat.Prime {p} := by')
        A(f'  refine erdos396_lucas {p} {a} (by norm_num) (by norm_num) (by decide +kernel) ?_')
        A('  intro q hq hqd')
        A(f'  have hfac : {p} - 1 = {fac} := by norm_num')
        A('  rw [hfac] at hqd')
        if len(f) > 1:
            A('  simp only [hq.dvd_mul] at hqd')
            A('  rcases hqd with ' + ' | '.join(['h']*len(f)))
            for q,e in f:
                A(f'  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_{q}).mp (hq.dvd_of_dvd_pow h)')
                A('    decide +kernel')
        else:
            q,e = f[0]
            A(f'  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq erdos396_pr_{q}).mp (hq.dvd_of_dvd_pow hqd)')
            A('  decide +kernel')
    else:
        A(f'lemma erdos396_pr_{p} : Nat.Prime {p} := by norm_num')
    A('')
def carry(q): return f'((Finset.Ico 1 (2 * {n} + 1)).filter fun j => {q} ^ j ≤ 2 * ({n} % {q} ^ j)).card'
for j,(q,e,ts) in enumerate(data):
    A(f'lemma erdos396_val_{j} : padicValNat {q} {P} ≤')
    A(f'    {carry(q)} :=')
    A(f'  erdos396_carry_cert {q} {e} {P} {n} erdos396_pr_{q} (by norm_num) (by decide +kernel)')
    A(f'    {{{", ".join(map(str,ts))}}} (by decide) (by decide +kernel)')
    A('')
fac = ' * ('.join(f'{q} ^ {e}' for q,e,_ in data) + ')'*(len(data)-1)
A(f'lemma erdos396_prod : ∏ i ∈ Finset.range {K}, ({n} - i) = {P} := by')
A('  simp only [Finset.prod_range_succ, Finset.prod_range_zero]')
A('  norm_num')
A('')
A(f'lemma erdos396_fac : ({P} : ℕ) = {fac} := by')
A('  decide +kernel')
A('')
A(f'lemma erdos396_main : Nat.descFactorial {n} {K} ∣ Nat.centralBinom {n} := by')
A(f'  have hne : ∀ i ∈ Finset.range {K}, ({n} : ℕ) - i ≠ 0 := by')
A('    intro i hi')
A('    have := Finset.mem_range.mp hi')
A('    omega')
A(f'  have hprod : (∏ i ∈ Finset.range {K}, ({n} - i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne')
A(f'  have hch : (2 * {n}).choose {n} ≠ 0 := (Nat.choose_pos (by omega)).ne\'')
A('  rw [Nat.descFactorial_eq_prod_range, Nat.centralBinom_eq_two_mul_choose]')
A('  rw [← Nat.factorization_prime_le_iff_dvd hprod hch]')
A('  intro p hp')
A(f'  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, kummer396_carries p {n} hp, erdos396_prod]')
A(f'  by_cases hd : p ∣ {P}')
A('  · rw [erdos396_fac] at hd')
A('    simp only [hp.dvd_mul] at hd')
A('    rcases hd with ' + ' | '.join(['h']*len(data)))
for j,(q,e,ts) in enumerate(data):
    A(f'    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp erdos396_pr_{q}).mp (hp.dvd_of_dvd_pow h)')
    A(f'      exact erdos396_val_{j}')
A('  · rw [padicValNat.eq_zero_of_not_dvd hd]')
A('    exact Nat.zero_le _')
A('')
A('end OMA.Helpers')
A('')
if test:
    A(f'theorem erdos396_test : ∃ n : ℕ, Nat.descFactorial n {K} ∣ Nat.centralBinom n :=')
    A(f'  ⟨{n}, OMA.Helpers.erdos396_main⟩')
else:
    A('theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1.H2 :=')
    A(f'  ⟨{n}, OMA.Helpers.erdos396_main⟩')
open(out,'w').write('\n'.join(L)+'\n')
print('primes in certificate:', len(data), ' largest:', data[-1][0], ' Lucas certificates:', len(lucas), ' bytes:', len('\n'.join(L).encode()))
