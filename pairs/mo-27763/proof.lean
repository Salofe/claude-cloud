import OMAStatements.S_mo_27763

namespace OMA.Helpers

open OMA.S_mo_27763

theorem mo27763_dispatch (k : ℕ) (b : Bool) :
    dispatch k b = (k / 2 + (if b then 0 else k % 2), k / 2 + (if b then k % 2 else 0),
      if k % 2 = 0 then b else !b) := by
  induction k generalizing b with
  | zero => simp [dispatch]
  | succ k ih =>
    rw [dispatch, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases b <;>
      simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, h,
        Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

theorem mo27763_eq (fresh : Bool) (coin : ℕ → Dir) (c : Conf) (d : Dir) (t : ℕ) :
    routed fresh coin c d t = split fresh coin c d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [routed, split, ih]
    simp only [mo27763_dispatch]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  intro fresh coin c d t
  exact OMA.Helpers.mo27763_eq fresh coin c d t
