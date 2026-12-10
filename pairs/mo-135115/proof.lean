import OMAStatements.S_mo_135115
import Mathlib

open OMA.S_mo_135115

namespace OMA.Helpers

variable {D S K : Type} {n : S → ℕ} {src : (s : S) → Fin (n s) → D} {dst : S → D}
  [Field K] {V : D → Type} [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]

theorem mo135115_wd (b : Ops K V n src dst) (I : (d : D) → Submodule K (V d))
    (hI : ∀ s (v : (i : Fin (n s)) → V (src s i)) i, v i ∈ I _ → b s v ∈ I _)
    (s : S) (v v' : (i : Fin (n s)) → V (src s i)) (h : ∀ i, v i - v' i ∈ I (src s i)) :
    b s v - b s v' ∈ I (dst s) := by
  have e := (b s).map_sub_map_piecewise v v' Finset.univ
  rw [Finset.piecewise_univ] at e
  rw [e]
  apply Submodule.sum_mem
  intro i _
  apply hI s _ i
  simp [h i]

/-- A chosen representative. -/
noncomputable def mo135115_rep (I : (d : D) → Submodule K (V d)) {d : D} (x : V d ⧸ I d) : V d :=
  (Submodule.Quotient.mk_surjective (I d) x).choose

theorem mo135115_rep_spec (I : (d : D) → Submodule K (V d)) {d : D} (x : V d ⧸ I d) :
    (I d).mkQ (mo135115_rep I x) = x :=
  (Submodule.Quotient.mk_surjective (I d) x).choose_spec

theorem mo135115_mkQ_eq (I : (d : D) → Submodule K (V d)) {d : D} (u w : V d)
    (h : u - w ∈ I d) : (I d).mkQ u = (I d).mkQ w := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact h

theorem mo135115_rep_sub (I : (d : D) → Submodule K (V d)) {d : D} (v : V d) :
    mo135115_rep I ((I d).mkQ v) - v ∈ I d := by
  rw [← Submodule.Quotient.eq]
  exact mo135115_rep_spec I ((I d).mkQ v)

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  intro D S K n src dst _ V _ _ b I hI
  classical
  have wd := mo135115_wd b I hI
  let R : ∀ s, ((i : Fin (n s)) → V (src s i) ⧸ I (src s i)) → (i : Fin (n s)) → V (src s i) :=
    fun s w i => mo135115_rep I (w i)
  have hR : ∀ s [DecidableEq (Fin (n s))] w i (z : V (src s i) ⧸ I (src s i)),
      R s (Function.update w i z) = Function.update (R s w) i (mo135115_rep I z) := by
    intro s _ w i z
    funext j
    by_cases hj : j = i
    · subst hj; simp [R]
    · simp [R, Function.update_of_ne hj]
  have upd : ∀ s [DecidableEq (Fin (n s))] (w : (i : Fin (n s)) → V (src s i)) i (z z' : V (src s i)),
      z - z' ∈ I (src s i) →
      (I (dst s)).mkQ (b s (Function.update w i z)) = (I (dst s)).mkQ (b s (Function.update w i z')) := by
    intro s _ w i z z' hz
    apply mo135115_mkQ_eq
    apply wd
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hz
    · simp [Function.update_of_ne hj]
  let q : Ops K (fun d => V d ⧸ I d) n src dst := fun s =>
    { toFun := fun w => (I (dst s)).mkQ (b s (R s w))
      map_update_add' := by
        intro _ w i x y
        rw [hR, hR, hR, ← map_add, ← MultilinearMap.map_update_add]
        apply upd
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add]
        have h := fun z => mo135115_rep_spec I (d := src s i) z
        simp only [Submodule.mkQ_apply] at h
        rw [h, h, h]
      map_update_smul' := by
        intro _ w i r x
        rw [hR, hR, ← map_smul, ← MultilinearMap.map_update_smul]
        apply upd
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul]
        have h := fun z => mo135115_rep_spec I (d := src s i) z
        simp only [Submodule.mkQ_apply] at h
        rw [h, h] }
  have hq : ∀ s (v : (i : Fin (n s)) → V (src s i)),
      q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v) := by
    intro s v
    show (I (dst s)).mkQ (b s (R s (fun i => (I _).mkQ (v i)))) = _
    apply mo135115_mkQ_eq
    apply wd
    intro i
    exact mo135115_rep_sub I (v i)
  refine ⟨q, hq, ?_⟩
  intro d a c hac y
  let x : (d : D) → ℕ → V d := fun d i => mo135115_rep I (y d i)
  have key : ∀ d (e : Expr n src dst K d), eval q y e = (I d).mkQ (eval b x e) := by
    intro d e
    induction e with
    | var d i => exact (mo135115_rep_spec I (y d i)).symm
    | zero d => simp [eval]
    | add a c iha ihc => simp [eval, iha, ihc]
    | scale k a ih => simp [eval, ih]
    | op s f ih =>
      simp only [eval]
      rw [show (fun i => eval q y (f i)) = (fun i => (I _).mkQ (eval b x (f i))) from funext ih]
      exact hq s _
  rw [key, key, hac x]
