import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3
import Mathlib

/-!
Step H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3: a monochromatic progression
with nonzero step for the block colouring `x ↦ 4 · f (v % N + 1) + v / N` of `ℤ/pℤ`
(`v` the least nonnegative representative, `2N < p ≤ 4N`) gives a monochromatic progression of `f`
in `[1, N]` with positive step.

Proof: blocks are below `4`, so equal colours force equal blocks `t` and equal `f`-values. The
numbers `v % N = v - N t` lie in `[0, N)` and are residues of a progression with the same nonzero
step, so their consecutive differences, lying in `[-N, N]` and congruent modulo `p > 2N`, are
equal. Reading backwards if needed gives a positive step; adding `1` lands in `[1, N]`.
-/

namespace OMA.Helpers

/-- Consecutive gaps of residues lifted from `[0, N]` modulo `p > 2N` are all equal. -/
lemma e142cyc_gap (k N p : ℕ) (hp : 2 * N < p) (x : ℕ → ℕ) (hx : ∀ i < k, x i ≤ N)
    (a d : ZMod p) (hxa : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    ∀ i, i + 1 < k → (x (i + 1) : ℤ) - x i = (x 1 : ℤ) - x 0 := by
  intro i hi
  have h0 := hxa 0 (by omega)
  have h1 := hxa 1 (by omega)
  have hi0 := hxa i (by omega)
  have hi1 := hxa (i + 1) hi
  set u : ℤ := ((x (i + 1) : ℤ) - x i) - ((x 1 : ℤ) - x 0) with hu
  have hcast : ((u : ℤ) : ZMod p) = 0 := by
    rw [hu]
    push_cast
    rw [h0, h1, hi0, hi1]
    push_cast
    ring
  have hdvd : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hcast
  have b0 := hx 0 (by omega)
  have b1 := hx 1 (by omega)
  have bi0 := hx i (by omega)
  have bi1 := hx (i + 1) hi
  have habs : |u| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- The lifted residues form an integer progression with a nonzero difference. -/
lemma e142cyc_lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (x : ℕ → ℕ)
    (hx : ∀ i < k, x i ≤ N) (a d : ZMod p) (hd : d ≠ 0)
    (hxa : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d) :
    (∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0)) ∧ (x 1 : ℤ) ≠ x 0 := by
  have hgap := e142cyc_gap k N p hp x hx a d hxa
  refine ⟨?_, ?_⟩
  · intro i
    induction i with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hgap n hn
      push_cast
      linear_combination h2 + h1
  · intro he
    have h0 := hxa 0 (by omega)
    have h1 := hxa 1 (by omega)
    have hn : x 1 = x 0 := by exact_mod_cast he
    have : (x 1 : ZMod p) = (x 0 : ZMod p) := by rw [hn]
    rw [h0, h1] at this
    apply hd
    simpa using this


/-- An integer progression of naturals with nonzero difference, read forwards or backwards,
is a positive-step progression of the same terms. -/
lemma e142cyc_orient (k : ℕ) (hk : 2 ≤ k) (x : ℕ → ℕ)
    (hlin : ∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0)) (hne : (x 1 : ℤ) ≠ x 0) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, ∃ j < k, a + i * d = x j := by
  set e : ℤ := (x 1 : ℤ) - x 0 with he
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨x (k - 1), (-e).toNat, by omega, fun i hi => ⟨k - 1 - i, by omega, ?_⟩⟩
    have h1 := hlin (k - 1) (by omega)
    have h2 := hlin (k - 1 - i) (by omega)
    have ht : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have hc1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by omega
    have hc2 : (((k - 1 - i : ℕ)) : ℤ) = (k : ℤ) - 1 - i := by omega
    have : ((x (k - 1) + i * (-e).toNat : ℕ) : ℤ) = (x (k - 1 - i) : ℤ) := by
      push_cast
      rw [ht, h1, h2, hc1, hc2]
      ring
    exact_mod_cast this
  · refine ⟨x 0, e.toNat, by omega, fun i hi => ⟨i, hi, ?_⟩⟩
    have h1 := hlin i hi
    have ht : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
    have : ((x 0 + i * e.toNat : ℕ) : ℤ) = (x i : ℤ) := by
      push_cast
      rw [ht, h1]
    exact_mod_cast this

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3.H1 := by
  intro k N p f hk hN hp hp4 ⟨a, d, hd, hmono⟩
  have : NeZero p := ⟨by omega⟩
  have hblk : ∀ i < k, (a + (i : ZMod p) * d).val / N = a.val / N ∧
      f ((a + (i : ZMod p) * d).val % N + 1) = f (a.val % N + 1) := by
    intro i hi
    have h := hmono i hi
    have hv : (a + (i : ZMod p) * d).val < p := ZMod.val_lt _
    have hav : a.val < p := ZMod.val_lt a
    have hb1 : (a + (i : ZMod p) * d).val / N < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hb2 : a.val / N < 4 := Nat.div_lt_of_lt_mul (by omega)
    generalize (a + (i : ZMod p) * d).val / N = s at h hb1 ⊢
    generalize a.val / N = t at h hb2 ⊢
    generalize f ((a + (i : ZMod p) * d).val % N + 1) = u at h ⊢
    generalize f (a.val % N + 1) = w at h ⊢
    constructor <;> omega
  let x : ℕ → ℕ := fun i ↦ (a + (i : ZMod p) * d).val % N
  have hxN : ∀ i < k, x i ≤ N := fun i _ ↦ (Nat.mod_lt _ hN).le
  have hxa : ∀ i < k, (x i : ZMod p) = (a - ((N * (a.val / N) : ℕ) : ZMod p)) + (i : ZMod p) * d := by
    intro i hi
    have hdm := Nat.mod_add_div (a + (i : ZMod p) * d).val N
    rw [(hblk i hi).1] at hdm
    have hc : ((x i + N * (a.val / N) : ℕ) : ZMod p) = a + (i : ZMod p) * d := by
      rw [hdm, ZMod.natCast_zmod_val]
    push_cast at hc ⊢
    linear_combination hc
  obtain ⟨hlin, hne⟩ := e142cyc_lift k N p hk hp x hxN _ d hd hxa
  obtain ⟨a', d', hd', hap⟩ := e142cyc_orient k hk x hlin hne
  obtain ⟨j0, hj0, hj0e⟩ := hap 0 (by omega)
  refine ⟨a' + 1, d', hd', fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hji⟩ := hap i hi
  have hxj : x j < N := Nat.mod_lt _ hN
  have he : a' + 1 + i * d' = x j + 1 := by omega
  have ha' : a' = x j0 := by simpa using hj0e
  rw [he, ha']
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  exact (hblk j hj).2.trans (hblk j0 hj0).2.symm
