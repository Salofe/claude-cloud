import OMAStatements.S_mo_352518

namespace OMA.Helpers

open Polynomial

theorem mo352518_real (c : ℝ) : Irreducible (X ^ 2 + C c : ℝ[X]) ↔ 0 < c := by
  have hm : (X ^ 2 + C c : ℝ[X]).Monic := monic_X_pow_add_C c (by norm_num)
  have hd : (X ^ 2 + C c : ℝ[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h (Real.sqrt (-c))
    rw [mem_roots hm.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C,
      Real.sq_sqrt (by linarith)]
    ring
  · intro hc x hx
    rw [mem_roots hm.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]

theorem mo352518_complex (c : ℂ) : ¬ Irreducible (X ^ 2 + C c : ℂ[X]) := by
  intro h
  have := IsAlgClosed.degree_eq_one_of_irreducible ℂ h
  rw [degree_X_pow_add_C (by norm_num)] at this
  norm_num at this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_352518.main :=
  ⟨fun c => Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C c),
   OMA.Helpers.mo352518_real,
   fun c => Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C c),
   OMA.Helpers.mo352518_complex⟩
