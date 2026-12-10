import OMAStatements.S_mo_114015
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_114015 Finset

/-- Weighted Lagrange-form sum of `f` over the nodes `y i`, `i ∈ s`. -/
noncomputable def m114E (f : ℚ → ℚ) (s : Finset ℕ) (y : ℕ → ℚ) (w : ℕ → ℚ) : ℚ :=
  ∑ i ∈ s, f (y i) / (w i * ∏ l ∈ s.erase i, (y i - y l))

theorem m114E_insert (f : ℚ → ℚ) (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) (y w : ℕ → ℚ) :
    m114E f (insert p s) y w = f (y p) / (w p * ∏ l ∈ s, (y p - y l)) +
      m114E f s y (fun i => w i * (y i - y p)) := by
  unfold m114E
  rw [sum_insert hp, erase_insert hp]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hne : i ≠ p := fun h => hp (h ▸ hi)
  rw [erase_insert_of_ne hne.symm, prod_insert (fun h => hp (mem_of_mem_erase h)), mul_assoc]

theorem m114E_congr (f : ℚ → ℚ) (s : Finset ℕ) (y y' w w' : ℕ → ℚ)
    (hy : ∀ i ∈ s, y' i = y i) (hw : ∀ i ∈ s, w' i = w i) :
    m114E f s y' w' = m114E f s y w := by
  unfold m114E
  refine sum_congr rfl fun i hi => ?_
  rw [hy i hi, hw i hi]
  congr 2
  exact prod_congr rfl fun l hl => by rw [hy l (mem_of_mem_erase hl)]

theorem m114_prod_ne (y : ℕ → ℚ) (s : Finset ℕ) (c : ℚ) (h : ∀ l ∈ s, y l ≠ c) :
    ∏ l ∈ s, (c - y l) ≠ 0 :=
  prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr (h l hl).symm

theorem m114_step (f : ℚ → ℚ) (a b : ℕ) (T : Finset ℕ) (ha : a ∉ insert b T) (hb : b ∉ T)
    (x : ℕ → ℚ) (hinj : Set.InjOn x (insert a (insert b T) : Finset ℕ)) (x' : ℕ → ℚ)
    (hx'b : x' b = x a) (hx'T : ∀ i ∈ T, x' i = x i) :
    m114E f (insert b T) x (fun _ => 1) - m114E f (insert b T) x' (fun _ => 1) =
      -(x a - x b) * m114E f (insert a (insert b T)) x (fun _ => 1) := by
  have haT : a ∉ T := fun h => ha (mem_insert_of_mem h)
  have hab : a ≠ b := fun h => ha (h ▸ mem_insert_self _ _)
  have mem_a : a ∈ (insert a (insert b T) : Finset ℕ) := mem_insert_self _ _
  have mem_b : b ∈ (insert a (insert b T) : Finset ℕ) := mem_insert_of_mem (mem_insert_self _ _)
  have mem_T : ∀ i ∈ T, i ∈ (insert a (insert b T) : Finset ℕ) :=
    fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
  have ne : ∀ u v, u ∈ (insert a (insert b T) : Finset ℕ) → v ∈ (insert a (insert b T) : Finset ℕ) →
      u ≠ v → x u ≠ x v := fun u v hu hv huv h => huv (hinj (by simpa using hu) (by simpa using hv) h)
  have hxab : x a - x b ≠ 0 := sub_ne_zero.mpr (ne a b mem_a mem_b hab)
  have hPa : ∏ l ∈ T, (x a - x l) ≠ 0 :=
    m114_prod_ne x T _ fun l hl => ne l a (mem_T l hl) mem_a (fun h => haT (h ▸ hl))
  have hPb : ∏ l ∈ T, (x b - x l) ≠ 0 :=
    m114_prod_ne x T _ fun l hl => ne l b (mem_T l hl) mem_b (fun h => hb (h ▸ hl))
  rw [m114E_insert f T b hb x, m114E_insert f T b hb x', m114E_insert f _ a ha x,
    m114E_insert f T b hb x]
  rw [m114E_congr f T x x' (fun i => 1 * (x i - x a)) (fun i => 1 * (x' i - x' b)) hx'T
    (fun i hi => by rw [hx'T i hi, hx'b])]
  have hP' : ∏ l ∈ T, (x' b - x' l) = ∏ l ∈ T, (x a - x l) :=
    prod_congr rfl fun l hl => by rw [hx'b, hx'T l hl]
  rw [hP', prod_insert hb, hx'b]
  have h1 : f (x b) / (1 * ∏ l ∈ T, (x b - x l)) - f (x a) / (1 * ∏ l ∈ T, (x a - x l)) =
      -(x a - x b) * (f (x a) / (1 * ((x a - x b) * ∏ l ∈ T, (x a - x l))) +
        f (x b) / (1 * (x b - x a) * ∏ l ∈ T, (x b - x l))) := by
    have hxba : x b - x a ≠ 0 := sub_ne_zero.mpr (ne b a mem_b mem_a hab.symm)
    field_simp
    ring
  have h2 : m114E f T x (fun i => 1 * (x i - x b)) - m114E f T x (fun i => 1 * (x i - x a)) =
      -(x a - x b) * m114E f T x (fun i => 1 * (x i - x a) * (x i - x b)) := by
    unfold m114E
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hia : x i - x a ≠ 0 :=
      sub_ne_zero.mpr (ne i a (mem_T i hi) mem_a fun h => haT (h ▸ hi))
    have hib : x i - x b ≠ 0 :=
      sub_ne_zero.mpr (ne i b (mem_T i hi) mem_b fun h => hb (h ▸ hi))
    have hP : ∏ l ∈ T.erase i, (x i - x l) ≠ 0 :=
      m114_prod_ne x _ _ fun l hl => ne l i (mem_T l (mem_of_mem_erase hl)) (mem_T i hi)
        (ne_of_mem_erase hl)
    field_simp
    ring
  linear_combination h1 + h2

theorem m114_main (f : ℚ → ℚ) (m : ℕ) : ∀ k j, j + k = m → ∀ x : ℕ → ℚ,
    Set.InjOn x (Icc j m : Finset ℕ) →
    (List.range' j k).foldr (fun i G => divDiff i G) (fun y => f (y m)) x =
      (-1) ^ k * m114E f (Icc j m) x (fun _ => 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj x _
    subst hj
    simp [m114E]
  | succ k ih =>
    intro j hj x hx
    rw [List.range'_succ, List.foldr_cons]
    have hjm : j + 1 ≤ m := by omega
    have hI1 : (Icc j m : Finset ℕ) = insert j (Icc (j + 1) m) :=
      (insert_Icc_add_one_left_eq_Icc (by omega)).symm
    have hI2 : (Icc (j + 1) m : Finset ℕ) = insert (j + 1) (Icc (j + 2) m) :=
      (insert_Icc_add_one_left_eq_Icc hjm).symm
    have hsub : Set.InjOn x (Icc (j + 1) m : Finset ℕ) :=
      hx.mono (by intro u hu; simp only [coe_Icc, Set.mem_Icc] at hu ⊢; omega)
    have hsw : Set.InjOn (x ∘ Equiv.swap j (j + 1)) (Icc (j + 1) m : Finset ℕ) := by
      intro u hu v hv h
      have mapin : ∀ w ∈ (Icc (j + 1) m : Set ℕ), Equiv.swap j (j + 1) w ∈ (Icc j m : Set ℕ) := by
        intro w hw
        simp only [coe_Icc, Set.mem_Icc] at hw ⊢
        rcases eq_or_ne w (j + 1) with rfl | h1
        · rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h1]; omega
      exact (Equiv.swap j (j + 1)).injective (hx (mapin u hu) (mapin v hv) h)
    have hdd : ∀ (G : (ℕ → ℚ) → ℚ) (z : ℕ → ℚ), divDiff j G z =
        (G z - G (z ∘ Equiv.swap j (j + 1))) / (z j - z (j + 1)) := fun _ _ => rfl
    rw [hdd]
    rw [ih (j + 1) (by omega) x hsub, ih (j + 1) (by omega) _ hsw]
    have key := m114_step f j (j + 1) (Icc (j + 2) m)
      (by simp only [mem_insert, mem_Icc]; omega) (by simp only [mem_Icc]; omega) x
      (by rw [← hI2, ← hI1]; exact hx) (x ∘ Equiv.swap j (j + 1))
      (by simp [Equiv.swap_apply_right])
      (fun i hi => by
        simp only [mem_Icc] at hi
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
    rw [← hI2, ← hI1] at key
    have hxj : x j - x (j + 1) ≠ 0 := by
      refine sub_ne_zero.mpr fun h => ?_
      have := hx (by simp only [coe_Icc, Set.mem_Icc]; omega)
        (by simp only [coe_Icc, Set.mem_Icc]; omega) h
      omega
    rw [← mul_sub, key]
    field_simp
    ring

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_114015.main := by
  intro m f x hx
  have hR : (Finset.range (m + 1)) = Finset.Icc 0 m := by
    rw [Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]
  unfold OMA.S_mo_114015.coxeterOp
  rw [List.range_eq_range', m114_main f m m 0 (by omega) x (by rw [← hR]; exact hx), ← hR]
  unfold m114E
  simp
