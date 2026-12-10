import OMAStatements.S_mo_135115
import Mathlib

/-! A multilinear map sending tuples with one entry in the ideal into the ideal changes by an
element of the ideal when every input changes by an element of the ideal (expand with
`map_add_univ`). Hence choosing lifts gives well-defined multilinear operations on the quotients,
compatible with `mkQ`, and every evaluation of a term in the quotient is `mkQ` of an evaluation
upstairs (induction on terms), so all laws descend. -/

namespace OMA.Helpers.MO135115

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] {N : Type} [AddCommGroup N] [Module K N]

theorem descend (f : MultilinearMap K M N) (I : ∀ i, Submodule K (M i)) (J : Submodule K N)
    (hf : ∀ v i, v i ∈ I i → f v ∈ J) (v v' : ∀ i, M i) (h : ∀ i, v i - v' i ∈ I i) :
    f v - f v' ∈ J := by
  have hsum := f.map_add_univ (v - v') v'
  rw [sub_add_cancel] at hsum
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)), Finset.piecewise_empty,
    add_sub_cancel_left]
  apply Submodule.sum_mem
  intro s hs
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs)
  obtain ⟨i, hi⟩ := hne
  apply hf _ i
  rw [Finset.piecewise_eq_of_mem _ _ _ hi]
  exact h i

noncomputable def lift' {P : Type} [AddCommGroup P] [Module K P] (I : Submodule K P) (x : P ⧸ I) : P :=
  (Submodule.Quotient.mk_surjective I x).choose

theorem mk_lift' {P : Type} [AddCommGroup P] [Module K P] (I : Submodule K P) (x : P ⧸ I) :
    Submodule.Quotient.mk (lift' I x) = x :=
  (Submodule.Quotient.mk_surjective I x).choose_spec

theorem lift'_sub_mem {P : Type} [AddCommGroup P] [Module K P] (I : Submodule K P) (p : P)
    (x : P ⧸ I) (hx : Submodule.Quotient.mk p = x) : lift' I x - p ∈ I := by
  rw [← Submodule.Quotient.eq, mk_lift', hx]

noncomputable def qmap (f : MultilinearMap K M N) (I : ∀ i, Submodule K (M i)) (J : Submodule K N)
    (hf : ∀ v i, v i ∈ I i → f v ∈ J) : MultilinearMap K (fun i => M i ⧸ I i) (N ⧸ J) where
  toFun w := J.mkQ (f (fun i => lift' (I i) (w i)))
  map_update_add' w i x y := by
    have e : ∀ z, (fun j => lift' (I j) (Function.update w i z j)) =
        Function.update (fun j => lift' (I j) (w j)) i (lift' (I i) z) := by
      intro z
      exact funext (Function.apply_update (fun j => lift' (I j)) w i z)
    rw [e, e, e, ← map_add, ← f.map_update_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    apply descend f I J hf
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      apply lift'_sub_mem
      simp [mk_lift']
    · simp [Function.update_of_ne hj]
  map_update_smul' w i c x := by
    have e : ∀ z, (fun j => lift' (I j) (Function.update w i z j)) =
        Function.update (fun j => lift' (I j) (w j)) i (lift' (I i) z) := by
      intro z
      exact funext (Function.apply_update (fun j => lift' (I j)) w i z)
    rw [e, e, ← map_smul, ← f.map_update_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    apply descend f I J hf
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      apply lift'_sub_mem
      simp [mk_lift']
    · simp [Function.update_of_ne hj]

theorem qmap_mk (f : MultilinearMap K M N) (I : ∀ i, Submodule K (M i)) (J : Submodule K N)
    (hf : ∀ v i, v i ∈ I i → f v ∈ J) (v : ∀ i, M i) :
    qmap f I J hf (fun i => (I i).mkQ (v i)) = J.mkQ (f v) := by
  show J.mkQ (f (fun i => lift' (I i) ((I i).mkQ (v i)))) = J.mkQ (f v)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  apply descend f I J hf
  intro i
  apply lift'_sub_mem
  rfl

end OMA.Helpers.MO135115

open OMA.S_mo_135115 OMA.Helpers.MO135115 in
theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  intro D S K n src dst _ V _ _ b I hI
  classical
  let q : Ops K (fun d => V d ⧸ I d) n src dst :=
    fun s => qmap (b s) (fun i => I (src s i)) (I (dst s)) (fun v i hv => hI s v i hv)
  have hq : ∀ s v, q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v) := by
    intro s v
    exact qmap_mk (b s) (fun i => I (src s i)) (I (dst s)) (fun v i hv => hI s v i hv) v
  refine ⟨q, hq, ?_⟩
  intro d a c hac y
  let x : (d : D) → ℕ → V d := fun d i => lift' (I d) (y d i)
  have key : ∀ {d} (e : Expr n src dst K d), eval q y e = (I d).mkQ (eval b x e) := by
    intro d e
    induction e with
    | var d i => simp [eval, x, mk_lift']
    | zero d => simp [eval]
    | add a c iha ihc => simp [eval, iha, ihc]
    | scale k a iha => simp [eval, iha]
    | op s f ih =>
      simp only [eval]
      rw [show (fun i => eval q y (f i)) = fun i => (I _).mkQ (eval b x (f i)) from funext ih]
      exact hq s _
  rw [key, key, hac x]
