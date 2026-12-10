import OMAStatements.S_mo_397275
import Mathlib

/-!
Proof idea. Induction on n with T^[n+1] f = T^[n] (T f); a path of length n+1 is a path of
length n with one extra step appended (Fin.snocEquiv), and pos of the extended path agrees with
pos of the old path up to time n.
-/

namespace OMA.Helpers
open OMA.S_mo_397275

theorem mo397275_pos_snoc {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) (e : Dir d) (k : ℕ) :
    pos x (Fin.snoc (α := fun _ => Dir d) s e) k = pos x s k + (if n < k then step e else 0) := by
  unfold pos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  abel

theorem mo397275_pos_succ {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) :
    pos x s (n + 1) = pos x s n := by
  unfold pos
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h1 : j.val < n + 1 := by omega
  have h2 : j.val < n := j.isLt
  simp only [h1, h2, if_true]

theorem mo397275_key (d : ℕ) (V : (Fin d → ℤ) → ℝ) (n : ℕ) :
    ∀ (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ),
      (T V)^[n] f x = (1 / (2 * (d : ℝ))) ^ n *
        ∑ s : Fin n → Dir d, (∏ k : Fin n, Real.exp (-V (pos x s k.val))) * f (pos x s n) := by
  induction n with
  | zero =>
    intro f x
    simp [pos]
  | succ n ih =>
    intro f x
    rw [Function.iterate_succ_apply, ih (T V f) x]
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Dir d)) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    unfold T
    rw [pow_succ, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mo397275_pos_snoc, lt_irrefl, if_false, add_zero]
    have h1 : ∀ k : Fin n, ¬ n < k.val := fun k => by omega
    simp only [h1, if_false, add_zero, lt_add_one, if_true]
    rw [mo397275_pos_succ]
    ring

theorem mo397275_main : type_of% @OMA.S_mo_397275.main := by
  intro d V f n x
  rw [mo397275_key, one_div_pow]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := OMA.Helpers.mo397275_main
