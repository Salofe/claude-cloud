import OMAStatements.S_mo_26294
import Mathlib

/-!
Proof idea. If every triple is independent, f is injective with nonzero values and the image of f
is disjoint from its translate by f 0, so 2n <= 2^r. Conversely the vectors (1, binary digits of i)
work: a dependent triple would give two equal vectors or an odd sum with first coordinate 1.
-/

namespace OMA.Helpers
open OMA.S_mo_26294

/-- From linear independence on `S`, a nonempty `T ⊆ S` has nonzero sum. -/
theorem mo26294_sum_ne {n r : ℕ} (f : Fin n → (Fin r → ZMod 2)) (S : Finset (Fin n))
    (hS : LinearIndependent (ZMod 2) (fun i : S => f i)) (T : Finset (Fin n)) (hT : T ⊆ S)
    (hne : T.Nonempty) : ∑ i ∈ T, f i ≠ 0 := by
  intro hsum
  rw [Fintype.linearIndependent_iff] at hS
  obtain ⟨a, ha⟩ := hne
  have key := hS (fun i => if (i : Fin n) ∈ T then 1 else 0) (by
    rw [← hsum]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_coe_sort S (fun i => if i ∈ T then f i else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨hT h, h⟩) ⟨a, hT ha⟩
  simp [ha] at key

theorem mo26294_add_self {r : ℕ} (v : Fin r → ZMod 2) : v + v = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _

theorem mo26294_third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · simp [h k hk]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_le_two (a := i) (b := j)
  omega

theorem mo26294_forward {n r : ℕ} (hn : 3 ≤ n) (f : Fin n → (Fin r → ZMod 2))
    (hf : ∀ S : Finset (Fin n), S.card = 3 → LinearIndependent (ZMod 2) (fun i : S => f i)) :
    2 * n ≤ 2 ^ r := by
  -- every triple of distinct indices
  have tri : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      LinearIndependent (ZMod 2) (fun i : ({a, b, c} : Finset (Fin n)) => f i) := by
    intro a b c hab hac hbc
    exact hf _ (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  have nz : ∀ i, f i ≠ 0 := by
    intro i hi
    obtain ⟨j, hj1, -⟩ := mo26294_third hn i i
    obtain ⟨k, hk1, hk2⟩ := mo26294_third hn i j
    have := mo26294_sum_ne f _ (tri i j k (Ne.symm hj1) (Ne.symm hk1) (Ne.symm hk2)) {i}
      (by simp) (by simp)
    simp [hi] at this
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hk1, hk2⟩ := mo26294_third hn i j
    have := mo26294_sum_ne f _ (tri i j k hne (Ne.symm hk1) (Ne.symm hk2)) {i, j}
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by simp)
    rw [Finset.sum_pair hne, hij, mo26294_add_self] at this
    exact this rfl
  set z : Fin n := ⟨0, by omega⟩
  set s := f z
  have disj : Disjoint (Finset.univ.image f) (Finset.univ.image (fun i => f i + s)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, hj⟩ := hv'
    -- f j + f z = f i
    by_cases hjz : j = z
    · rw [hjz, mo26294_add_self] at hj; exact nz i hj.symm
    by_cases hiz : i = z
    · apply nz j
      have : f j + s + s = f i + s := by rw [hj]
      rw [add_assoc, mo26294_add_self, add_zero, hiz] at this
      rw [this]; exact mo26294_add_self _
    by_cases hij : i = j
    · subst hij
      apply nz z
      have : f i + s - f i = f i - f i := by rw [hj]
      simpa using this
    have := mo26294_sum_ne f _ (tri i j z hij hiz hjz) {i, j, z} (subset_refl _) (by simp)
    rw [Finset.sum_insert (by simp [hij, hiz]), Finset.sum_pair hjz, ← add_assoc]
      at this
    apply this
    rw [← hj]
    rw [show f j + s + f j + s = (f j + s) + (f j + s) by abel]
    exact mo26294_add_self _
  have hcard := Finset.card_le_univ (Finset.univ.image f ∪ Finset.univ.image (fun i => f i + s))
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ (fun a b h => inj (add_right_cancel h))] at hcard
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_fun, ZMod.card] at hcard
  omega

/-- The vector `(1, bits of i)`. -/
def mo26294_vec (r : ℕ) (i : ℕ) : Fin r → ZMod 2 :=
  fun k => if k.val = 0 then 1 else (if i.testBit (k.val - 1) then 1 else 0)

theorem mo26294_vec_inj {n r : ℕ} (h : 2 * n ≤ 2 ^ r) (i j : Fin n)
    (hv : mo26294_vec r i.val = mo26294_vec r j.val) : i = j := by
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; have := i.isLt; simp at h; omega
    · exact h0
  have hlt : ∀ x : Fin n, x.val < 2 ^ (r - 1) := by
    intro x
    have : 2 * n ≤ 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']; rwa [Nat.sub_add_cancel hr]
    have := x.isLt; omega
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < r - 1
  · have := congrFun hv ⟨b + 1, by omega⟩
    simp only [mo26294_vec, Nat.add_sub_cancel] at this
    by_cases h1 : i.val.testBit b <;> by_cases h2 : j.val.testBit b <;> simp_all
  · push_neg at hb
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt i) (Nat.pow_le_pow_right (by norm_num) hb)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hlt j) (Nat.pow_le_pow_right (by norm_num) hb))]

theorem mo26294_backward {n r : ℕ} (hn : 3 ≤ n) (h : 2 * n ≤ 2 ^ r) :
    ∃ f : Fin n → (Fin r → ZMod 2),
      ∀ S : Finset (Fin n), S.card = 3 → LinearIndependent (ZMod 2) (fun i : S => f i) := by
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  refine ⟨fun i => mo26294_vec r i.val, fun S hS => ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  have inj := fun x y => mo26294_vec_inj (n := n) h x y
  set v : Fin n → (Fin r → ZMod 2) := fun i => mo26294_vec r i.val with hvdef
  have c0 : ∀ x : Fin n, v x ⟨0, hr⟩ = 1 := by intro x; simp [hvdef, mo26294_vec]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g' : Fin n → ZMod 2 := fun x => if hx : x ∈ ({a, b, c} : Finset (Fin n)) then g ⟨x, hx⟩ else 0
  have hsum : g' a • v a + g' b • v b + g' c • v c = 0 := by
    rw [← hg]
    rw [show (∑ i : ({a, b, c} : Finset (Fin n)), g i • v i) =
        ∑ x ∈ ({a, b, c} : Finset (Fin n)), g' x • v x from ?_]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    · rw [← Finset.sum_coe_sort ({a, b, c} : Finset (Fin n)) (fun x => g' x • v x)]
      apply Fintype.sum_congr
      intro x
      have hx : g' x = g x := by simp only [g', dif_pos x.2]
      rw [hx]
  have e0 := congrFun hsum ⟨0, hr⟩
  simp only [Pi.add_apply, Pi.smul_apply, c0, smul_eq_mul, mul_one, Pi.zero_apply] at e0
  have pair : ∀ x y : Fin n, x ≠ y → v x + v y ≠ 0 := by
    intro x y hxy hs
    apply hxy; apply inj
    show v x = v y
    have : v x = -v y := eq_neg_of_add_eq_zero_left hs
    rw [this]; funext k; simp only [Pi.neg_apply]; exact ZMod.neg_eq_self_mod_two _
  have ga : g' a = 0 ∧ g' b = 0 ∧ g' c = 0 := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (g' a) with ha | ha <;> rcases h01 (g' b) with hb | hb <;>
      rcases h01 (g' c) with hc | hc <;>
      rw [ha, hb, hc] at hsum e0 <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hsum e0 <;>
      first
        | exact ⟨ha, hb, hc⟩
        | exact absurd e0 (by decide)
        | exact absurd hsum (pair b c hbc)
        | exact absurd hsum (pair a c hac)
        | exact absurd hsum (pair a b hab)
  intro i
  obtain ⟨x, hx⟩ := i
  have : g ⟨x, hx⟩ = g' x := by simp only [g', dif_pos hx]
  rw [this]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ga.1
  · exact ga.2.1
  · exact ga.2.2

theorem mo26294_main : type_of% @OMA.S_mo_26294.main := by
  intro n r hn
  exact ⟨fun ⟨f, hf⟩ => mo26294_forward hn f hf, mo26294_backward hn⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_26294.main := OMA.Helpers.mo26294_main
