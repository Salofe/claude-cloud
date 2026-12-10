import OMAStatements.S_mo_243065
import Mathlib

/-! Commutation moves preserve the sum of generator indices and braid moves change it by one, so
its parity is a proper 2-colouring of the graph. A walk supported on edges therefore keeps all its
mass on one colour class at each time, while stationarity forces each class to carry exactly half
of the stationary mass. The total variation distance is then at least one half. -/

open OMA.S_mo_243065

namespace OMA.Helpers

def wsum243065 {n : ℕ} (w : Word n) : ℕ := (w.map Fin.val).sum

theorem comm_sum243065 {n : ℕ} {x y : Word n} (h : Comm x y) : wsum243065 x = wsum243065 y := by
  obtain ⟨l, r, i, j, _, rfl, rfl⟩ := h
  simp [wsum243065, List.sum_append]
  omega

theorem eqv_sum243065 {n : ℕ} {x y : Word n} (h : Relation.EqvGen Comm x y) :
    wsum243065 x = wsum243065 y := by
  induction h with
  | rel _ _ h => exact comm_sum243065 h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem triple_sum243065 {n : ℕ} {x y : Word n} (h : Triple x y) :
    wsum243065 y = wsum243065 x + 1 := by
  obtain ⟨l, r, i, j, hj, rfl, rfl⟩ := h
  simp [wsum243065, List.sum_append]
  omega

def par243065 {n : ℕ} {b : Word n} (v : V b) : ℕ :=
  Quotient.lift (s := commSetoid b) (fun x : H b => wsum243065 x.val % 2)
    (fun x y h => congrArg (· % 2) (eqv_sum243065 h)) v

theorem par_mk243065 {n : ℕ} {b : Word n} (x : H b) :
    par243065 (Quotient.mk (commSetoid b) x) = wsum243065 x.val % 2 := rfl

theorem par_lt243065 {n : ℕ} {b : Word n} (v : V b) : par243065 v < 2 := by
  induction v using Quotient.inductionOn with
  | h x => rw [par_mk243065]; exact Nat.mod_lt _ (by norm_num)

theorem edge_par243065 {n : ℕ} {b : Word n} {u v : V b} (h : Edge u v) :
    par243065 u ≠ par243065 v := by
  obtain ⟨x, y, rfl, rfl, h | h⟩ := h
  · rw [par_mk243065, par_mk243065, triple_sum243065 h]; omega
  · rw [par_mk243065, par_mk243065, triple_sum243065 h]; omega

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_243065.main := by
  intro n b _ _ P π hP0 hP1 hPE hπ0 hπ1 hπs a t
  intro evolve start
  have hsame : ∀ u v : V b, par243065 u = par243065 v → P u v = 0 := by
    intro u v h
    exact hPE u v (fun he => edge_par243065 he h)
  -- the walk stays on one colour class
  have claim : ∀ s : ℕ, (∀ v, 0 ≤ (evolve^[s]) start v) ∧ (∑ v, (evolve^[s]) start v = 1) ∧
      ∀ v, (evolve^[s]) start v ≠ 0 → par243065 v = (par243065 a + s) % 2 := by
    intro s
    induction s with
    | zero =>
      refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
      · simp only [Function.iterate_zero, id, start]; split_ifs <;> norm_num
      · simp [start]
      · simp only [Function.iterate_zero, id, start] at hv
        split_ifs at hv with h
        · subst h; have := par_lt243065 v; omega
        · exact absurd rfl hv
    | succ s ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨fun v => Finset.sum_nonneg (fun u _ => mul_nonneg (h0 u) (hP0 u v)), ?_,
        fun v hv => ?_⟩
      · simp only [evolve]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hP1, mul_one]
        exact h1
      · obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
        have hu1 : (evolve^[s]) start u ≠ 0 := left_ne_zero_of_mul hu
        have hu2 : P u v ≠ 0 := right_ne_zero_of_mul hu
        have hpu := h2 u hu1
        have hne : par243065 u ≠ par243065 v := fun h => hu2 (hsame u v h)
        have := par_lt243065 u
        have := par_lt243065 v
        omega
  obtain ⟨_, hsum, hsupp⟩ := claim t
  set μ := (evolve^[t]) start with hμ
  set c := (par243065 a + t) % 2 with hc
  -- each colour class has half of the stationary mass
  have hclass : ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), π v =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ par243065 v = c), π v := by
    have e1 : ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), π v =
        ∑ u, π u * ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), P u v := by
      rw [Finset.sum_congr rfl (fun v _ => (hπs v).symm), Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
    have e2 : ∀ u, ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), P u v =
        if par243065 u = c then 0 else 1 := by
      intro u
      split_ifs with hu
      · exact Finset.sum_eq_zero (fun v hv => hsame u v (by
          rw [Finset.mem_filter] at hv; rw [hu, hv.2]))
      · rw [← hP1 u, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v => par243065 v = c) (P u)]
        have : ∑ v ∈ Finset.univ.filter (fun v => ¬ par243065 v = c), P u v = 0 :=
          Finset.sum_eq_zero (fun v hv => hsame u v (by
            rw [Finset.mem_filter] at hv
            have := par_lt243065 u; have := par_lt243065 v
            have := hv.2
            omega))
        rw [this, add_zero]
    rw [e1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [e2 u]
    split_ifs <;> simp
  have hhalf := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => par243065 v = c) π
  rw [hπ1] at hhalf
  have hμout : ∀ v, ¬ par243065 v = c → μ v = 0 := by
    intro v hv
    by_contra h
    exact hv (hsupp v h)
  have hμin : ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), μ v = 1 := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => par243065 v = c) μ
    rw [Finset.sum_eq_zero (fun v hv => hμout v (Finset.mem_filter.mp hv).2), add_zero,
      hsum] at this
    exact this
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => par243065 v = c) (fun v => |μ v - π v|)
  have hout : ∑ v ∈ Finset.univ.filter (fun v => ¬ par243065 v = c), |μ v - π v| =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ par243065 v = c), π v := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hμout v (Finset.mem_filter.mp hv).2, zero_sub, abs_neg, abs_of_nonneg (hπ0 v)]
  have hin : |∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), (μ v - π v)| ≤
      ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), |μ v - π v| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_sub_distrib, hμin] at hin
  have hle : (1 : ℝ) ≤ ∑ v, |μ v - π v| := by
    rw [← hsplit, hout]
    have h1 : |1 - ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), π v| = 1 / 2 := by
      rw [show ∑ v ∈ Finset.univ.filter (fun v => par243065 v = c), π v = 1 / 2 by linarith]
      norm_num
    linarith
  linarith
