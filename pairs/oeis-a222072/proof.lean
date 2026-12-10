import OMAStatements.S_oeis_a222072

/-!
Proof of the double series for A222072: with `f m = 1 / (2m+1)^2`,
  Sum_{i} Sum_{j} f i * f (i + j + 1) = pi^4 / 384.

* The odd parts of zeta(2) and zeta(4): `Sum f m = pi^2/8` and `Sum f m ^ 2 = pi^4/96`
  (the even terms are `1/4` resp. `1/16` of the whole series).
* On pairs `(i, k)`, the product `f i * f k` (total `(pi^2/8)^2`) splits into the part with
  `i < k`, the part with `k < i` (the same sum, by swapping) and the diagonal (total `pi^4/96`).
  So the part with `i < k` sums to `((pi^2/8)^2 - pi^4/96) / 2 = pi^4/384`.
* Summing that part fiberwise over `i`, the fiber of `i` is `Sum_j f i * f (i + j + 1)`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a222072 Finset

/-- The odd reciprocal square `1 / (2m+1)^2`. -/
noncomputable def a222072F (m : ℕ) : ℝ := oddPower 2 m

theorem a222072F_nonneg (m : ℕ) : 0 ≤ a222072F m := by
  unfold a222072F oddPower
  positivity

theorem a222072_odd_two : HasSum a222072F (Real.pi ^ 2 / 8) := by
  have hall := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have h := hall.mul_left (1 / 4)
    have e1 : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) =
        fun i : ℕ => 1 / 4 * (1 / (i : ℝ) ^ 2) := by
      funext k
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv]
      norm_num
    have e2 : Real.pi ^ 2 / 24 = 1 / 4 * (Real.pi ^ 2 / 6) := by ring
    rw [e1, e2]
    exact h
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  have hodd : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hall.summable.comp_injective hinj
  have htot := HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) heven hodd.hasSum
  have huniq := htot.unique hall
  have hval : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    linarith
  have := hodd.hasSum
  rw [hval] at this
  exact this

theorem a222072_odd_four :
    HasSum (fun m => a222072F m * a222072F m) (Real.pi ^ 4 / 96) := by
  have hall := hasSum_zeta_four
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 1440) := by
    have h := hall.mul_left (1 / 16)
    have e1 : (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 4) =
        fun i : ℕ => 1 / 16 * (1 / (i : ℝ) ^ 4) := by
      funext k
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv]
      norm_num
    have e2 : Real.pi ^ 4 / 1440 = 1 / 16 * (Real.pi ^ 4 / 90) := by ring
    rw [e1, e2]
    exact h
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  have hodd : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4) :=
    hall.summable.comp_injective hinj
  have htot := HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) heven hodd.hasSum
  have huniq := htot.unique hall
  have hval : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4 = Real.pi ^ 4 / 96 := by
    linarith
  have h2 := hodd.hasSum
  rw [hval] at h2
  convert h2 using 1
  funext m
  unfold a222072F oddPower
  rw [div_mul_div_comm, one_mul, ← pow_add]

/-- The part of the product series with `i < k`. -/
noncomputable def a222072G (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 then a222072F p.1 * a222072F p.2 else 0

/-- The diagonal part of the product series. -/
noncomputable def a222072D (p : ℕ × ℕ) : ℝ :=
  if p.1 = p.2 then a222072F p.1 * a222072F p.2 else 0

theorem a222072_prod_summable :
    Summable (fun p : ℕ × ℕ => a222072F p.1 * a222072F p.2) :=
  a222072_odd_two.summable.mul_of_nonneg a222072_odd_two.summable
    (fun m => a222072F_nonneg m) (fun m => a222072F_nonneg m)

theorem a222072_split (p : ℕ × ℕ) :
    a222072F p.1 * a222072F p.2 = a222072G p + a222072G p.swap + a222072D p := by
  unfold a222072G a222072D
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · have h1 : ¬ p.1 < p.2 := not_lt.2 h.le
    have h2 : p.1 ≠ p.2 := h.ne'
    simp only [h1, h2, h, Prod.fst_swap, Prod.snd_swap, if_true, if_false]
    ring

theorem a222072G_summable : Summable a222072G := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) a222072_prod_summable
  · unfold a222072G
    split_ifs
    · exact mul_nonneg (a222072F_nonneg _) (a222072F_nonneg _)
    · exact le_refl 0
  · unfold a222072G
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (a222072F_nonneg _) (a222072F_nonneg _)

theorem a222072D_hasSum : HasSum a222072D (Real.pi ^ 4 / 96) := by
  have hinj : Function.Injective (fun i : ℕ => (i, i)) := fun a b h => by
    simpa using congrArg Prod.fst h
  rw [← hinj.hasSum_iff]
  · convert a222072_odd_four using 1
    funext m
    simp [a222072D]
  · intro p hp
    unfold a222072D
    split_ifs with h
    · exact absurd ⟨p.1, by ext <;> simp [h]⟩ hp
    · rfl

theorem a222072G_hasSum : HasSum a222072G (Real.pi ^ 4 / 384) := by
  have hG := a222072G_summable.hasSum
  have hGs : HasSum (a222072G ∘ (Equiv.prodComm ℕ ℕ)) (∑' p, a222072G p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hG
  have hsum := (hG.add hGs).add a222072D_hasSum
  have hprod := a222072_odd_two.mul a222072_odd_two a222072_prod_summable
  have heq : ∀ p : ℕ × ℕ, a222072G p + (a222072G ∘ (Equiv.prodComm ℕ ℕ)) p + a222072D p =
      a222072F p.1 * a222072F p.2 := by
    intro p
    rw [a222072_split p]
    rfl
  have hsum' : HasSum (fun p : ℕ × ℕ => a222072F p.1 * a222072F p.2)
      (∑' p, a222072G p + ∑' p, a222072G p + Real.pi ^ 4 / 96) := by
    refine hsum.congr_fun ?_
    intro p
    exact (heq p).symm
  have hu := hsum'.unique hprod
  have hval : ∑' p, a222072G p = Real.pi ^ 4 / 384 := by
    linarith
  rw [hval] at hG
  exact hG

theorem a222072_fiber (i : ℕ) :
    ∑' k, a222072G (i, k) = ∑' j : ℕ, oddPower 2 i * oddPower 2 (i + j + 1) := by
  have hs : Summable (fun k => a222072G (i, k)) := a222072G_summable.prod_factor i
  rw [← hs.sum_add_tsum_nat_add (i + 1)]
  have h0 : ∑ k ∈ range (i + 1), a222072G (i, k) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have : ¬ i < k := by
      have := Finset.mem_range.1 hk
      omega
    simp [a222072G, this]
  rw [h0, zero_add]
  congr 1
  funext j
  have : i < j + (i + 1) := by omega
  simp only [a222072G, this, if_true, a222072F]
  congr 2
  ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a222072.main := by
  refine ⟨fun i => ?_, ?_⟩
  · have h : Summable (fun j : ℕ => a222072F (j + (i + 1))) :=
      (summable_nat_add_iff (i + 1)).2 a222072_odd_two.summable
    refine (h.mul_left (OMA.S_oeis_a222072.oddPower 2 i)).congr (fun j => ?_)
    simp only [a222072F]
    congr 2
    ring
  · have h := a222072G_hasSum.prod_fiberwise
      (fun i => (a222072G_summable.prod_factor i).hasSum)
    simp only [a222072_fiber] at h
    exact h
