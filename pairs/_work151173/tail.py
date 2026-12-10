import sys, json
K=int(sys.argv[1]); info=json.load(open('inst.txt')); T=info['T']; M=info['M']
ks=list(range(1,K+1))
setlit='{'+', '.join(map(str,ks))+'}'
ins=' '.join(['Finset.prod_insert (by decide),']*(K-1))
def nest(terms):
    s=terms[-1]
    for t in reversed(terms[:-1]): s=f'{t} * ({s})'
    return s
F=[f'sgpF {k}' for k in ks]; Dd=[f'(1 - X ^ ({k} * sgpPer {k}))' for k in ks]
Tr=[f'sgpPS (sgpTrunc {k} (sgpPer {k}) (sgpEps {k}))' for k in ks]
pats=json.loads(sys.argv[2])
perrw=', '.join(f'show sgpPer {k} = {len(pats[k-1])} from rfl' for k in ks)
print(f'''
theorem sgpPer_pos (k : ℕ) : 0 < sgpPer k := by
  unfold sgpPer sgpPat; split <;> simp

theorem sgpEps_zero (k : ℕ) : sgpEps k 0 = 1 := by simp [sgpEps]

theorem sgp_getD_pm (l : List ℤ) (hl : ∀ x ∈ l, x = 1 ∨ x = -1) (i : ℕ) :
    l.getD i 1 = 1 ∨ l.getD i 1 = -1 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simpa using hl a (by simp)
    | succ i => simpa using ih (fun x hx => hl x (by simp [hx])) i

theorem sgpPat_pm (k : ℕ) : ∀ x ∈ sgpPat k, x = 1 ∨ x = -1 := by
  unfold sgpPat; split <;> decide

theorem sgpEps_pm (k j : ℕ) : sgpEps k j = 1 ∨ sgpEps k j = -1 := by
  unfold sgpEps; split
  · left; rfl
  · exact sgp_getD_pm _ (sgpPat_pm k) _

theorem sgpEps_per (k j : ℕ) (hj : 1 ≤ j) : sgpEps k (j + sgpPer k) = sgpEps k j := by
  unfold sgpEps
  have h1 : j + sgpPer k ≠ 0 := by omega
  have h2 : j ≠ 0 := by omega
  rw [if_neg h1, if_neg h2]
  congr 1
  have : j + sgpPer k - 1 = (j - 1) + sgpPer k := by omega
  rw [this, Nat.add_mod_right]

noncomputable def sgpF (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then sgpEps k (m / k) else 0

theorem sgpF_mul (k : ℕ) (hk : 0 < k) :
    sgpF k * (1 - X ^ (k * sgpPer k)) = sgpPS (sgpTrunc k (sgpPer k) (sgpEps k)) :=
  factor_mul_binom k (sgpPer k) hk (sgpPer_pos k) (sgpEps k) (sgpEps_per k)

theorem sgp_prodF : ∏ k ∈ Finset.Icc 1 {K}, sgpF k = {nest(F)} := by
  rw [show Finset.Icc 1 {K} = {setlit} from by decide]
  rw [{ins} Finset.prod_singleton]

theorem sgp_prodD : ∏ k ∈ Finset.Icc 1 {K}, (1 - X ^ (k * sgpPer k) : PowerSeries ℤ) = {nest(Dd)} := by
  rw [show Finset.Icc 1 {K} = {setlit} from by decide]
  rw [{ins} Finset.prod_singleton]

theorem sgp_PD : (∏ k ∈ Finset.Icc 1 {K}, sgpF k) * (∏ k ∈ Finset.Icc 1 {K}, (1 - X ^ (k * sgpPer k) : PowerSeries ℤ))
    = sgpPS sgpN := by
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl (fun k hk => sgpF_mul k (by simp at hk; omega))]
  rw [show Finset.Icc 1 {K} = {setlit} from by decide]
  rw [{ins} Finset.prod_singleton]
  simp only [sgpN, sgpPS_mul]
  rw [show sgpPS [1] = 1 by rw [sgpPS_cons, sgpPS_nil]; simp]
  ring

theorem sgp_Dne : (∏ k ∈ Finset.Icc 1 {K}, (1 - X ^ (k * sgpPer k) : PowerSeries ℤ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk h
  have hq : 0 < k * sgpPer k := Nat.mul_pos (by simp at hk; omega) (sgpPer_pos k)
  have := congrArg (coeff 0) h
  rw [map_sub, coeff_X_pow, if_neg (by omega)] at this
  simp at this

theorem sgp_main_id : (1 - X ^ {T}) * (∏ k ∈ Finset.Icc 1 {K}, sgpF k) = sgpPS sgpR := by
  apply mul_left_cancel₀ sgp_Dne
  have h := congrArg sgpPS sgp_identity
  rw [sgpPS_padB, sgpPS_padB] at h
  simp only [sgpPS_sub] at h
  rw [← sgp_PD] at h
  rw [sgp_prodD] at h ⊢
  simp only [{perrw}, Nat.reduceMul] at h ⊢
  linear_combination h

def sgpC : ℕ → ℕ → ℤ
  | 0, n => sgpR.getD n 0
  | f + 1, n => sgpR.getD n 0 + if {T} ≤ n then sgpC f (n - {T}) else 0

theorem sgp_coeff_rec (n : ℕ) : coeff n (∏ k ∈ Finset.Icc 1 {K}, sgpF k) =
    sgpR.getD n 0 + if {T} ≤ n then coeff (n - {T}) (∏ k ∈ Finset.Icc 1 {K}, sgpF k) else 0 := by
  have h := congrArg (coeff n) sgp_main_id
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul'] at h
  simp only [sgpPS, coeff_mk] at h
  linear_combination h

theorem sgpC_fuel : ∀ f g n, n ≤ f → n ≤ g → sgpC f n = sgpC g n := by
  intro f
  induction f with
  | zero => intro g n hf hg; have : n = 0 := by omega
            subst this; cases g <;> simp [sgpC]
  | succ f ih =>
    intro g n hf hg
    cases g with
    | zero => have : n = 0 := by omega
              subst this; simp [sgpC]
    | succ g =>
      simp only [sgpC]
      split_ifs with h
      · rw [ih g (n - {T}) (by omega) (by omega)]
      · rfl

theorem sgp_coeff_eq (n : ℕ) : coeff n (∏ k ∈ Finset.Icc 1 {K}, sgpF k) = sgpC n n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sgp_coeff_rec]
    cases n with
    | zero => simp [sgpC]
    | succ m =>
      simp only [sgpC]
      split_ifs with h
      · rw [ih _ (by omega), sgpC_fuel (m + 1 - {T}) m _ le_rfl (by omega)]
      · rfl

set_option maxRecDepth 100000 in
theorem sgp_check : ∀ n < {M}, sgpC n n = -1 ∨ sgpC n n = 0 ∨ sgpC n n = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sgpR_zero (n : ℕ) (hn : {M} ≤ n) : sgpR.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [show sgpR.length = {M} from by decide]; omega)]
  rfl

theorem sgp_all (n : ℕ) : coeff n (∏ k ∈ Finset.Icc 1 {K}, sgpF k) = -1 ∨
    coeff n (∏ k ∈ Finset.Icc 1 {K}, sgpF k) = 0 ∨ coeff n (∏ k ∈ Finset.Icc 1 {K}, sgpF k) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < {M}
    · rw [sgp_coeff_eq]; exact sgp_check n hn
    · rw [sgp_coeff_rec, sgpR_zero n (by omega), zero_add, if_pos (by omega)]
      exact ih _ (by omega)
''')
