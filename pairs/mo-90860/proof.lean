import OMAStatements.S_mo_90860
import Mathlib

namespace OMA.Helpers.Torsion90860
open FirstOrder FirstOrder.Language OMA.S_mo_90860

theorem realize_close {M : Type} [L.Structure M] (s t : L.Term (Empty ⊕ Fin 1)) :
    M ⊨ close s t ↔ ∀ x : M, s.realize (Sum.elim (default : Empty → M) (fun _ => x)) =
      t.realize (Sum.elim (default : Empty → M) (fun _ => x)) := by
  simp only [close, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.Realize]
  constructor
  · intro h x
    have := h x
    exact this
  · intro h x
    have := h x
    exact this

variable {M : Type} [L.Structure M]

def z (M : Type) [L.Structure M] : M := Structure.funMap (L := L) (Sum.inl ⟨rfl⟩) Fin.elim0
def ad (a b : M) : M := Structure.funMap (L := L) (Sum.inr ⟨rfl⟩) ![a, b]
def mul (x : M) : ℕ → M
  | 0 => z M
  | k + 1 => ad (mul x k) x

theorem realize_zero {α : Type} (v : α → M) : (zero : L.Term α).realize v = z M := by
  simp only [zero, Term.realize, z]; congr 1; funext i; exact i.elim0
theorem realize_add {α : Type} (v : α → M) (s t : L.Term α) :
    (add s t).realize v = ad (s.realize v) (t.realize v) := by
  simp only [add, Term.realize, ad]; congr 1; funext i; fin_cases i <;> rfl
theorem realize_multiple {α : Type} (v : α → M) (x : L.Term α) (n : ℕ) :
    (multiple n x).realize v = mul (x.realize v) n := by
  induction n with
  | zero => simp only [multiple, mul]; exact realize_zero v
  | succ k ih => simp only [multiple, mul]; rw [realize_add, ih]

theorem identity_iff : M ⊨ identity ↔ ∀ x : M, ad (z M) x = x := by
  rw [identity, realize_close]; simp [realize_add, realize_zero]
theorem exponent_iff (n : ℕ) : M ⊨ exponent n ↔ ∀ x : M, mul x n = z M := by
  rw [exponent, realize_close]; simp [realize_multiple, realize_zero]
theorem triviality_iff : M ⊨ triviality ↔ ∀ x : M, x = z M := by
  rw [triviality, realize_close]; simp [realize_zero]

end OMA.Helpers.Torsion90860

namespace OMA.Helpers.Torsion90860
open FirstOrder FirstOrder.Language OMA.S_mo_90860

def fm2 : ∀ {n}, L.Functions n → (Fin n → ZMod 2) → ZMod 2
  | _, Sum.inl _, _ => 0
  | _, Sum.inr ⟨h⟩, xs => xs ⟨0, by omega⟩ + xs ⟨1, by omega⟩

instance strZ : L.Structure (ZMod 2) where
  funMap := fm2
  RelMap := fun r => Empty.elim r

instance strP : L.Structure PUnit.{1} where
  funMap := fun _ _ => PUnit.unit
  RelMap := fun r => Empty.elim r

theorem z_Z : z (ZMod 2) = 0 := rfl
theorem ad_Z (a b : ZMod 2) : ad a b = a + b := rfl
theorem mul_Z (x : ZMod 2) (n : ℕ) : mul x n = (n : ZMod 2) * x := by
  induction n with
  | zero => simp [mul, z_Z]
  | succ k ih => simp only [mul]; rw [ad_Z, ih]; push_cast; ring

instance modelZ : A₂.Model (ZMod 2) := by
  refine ⟨fun φ hφ => ?_⟩
  simp only [A₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl
  · rw [identity_iff]; intro x; rw [ad_Z, z_Z, zero_add]
  · rw [exponent_iff]; intro x; rw [mul_Z, z_Z]
    have : ((6 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]

instance modelP : (A₁ ∪ A₂).Model PUnit.{1} := by
  refine ⟨fun φ hφ => ?_⟩
  simp only [A₁, A₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with (rfl | rfl) | (rfl | rfl) <;>
    first | (rw [identity_iff]; intro x; exact Subsingleton.elim _ _) |
      (rw [exponent_iff]; intro x; exact Subsingleton.elim _ _)

end OMA.Helpers.Torsion90860

open FirstOrder FirstOrder.Language OMA.S_mo_90860 OMA.Helpers.Torsion90860 in
theorem OMA.solution : type_of% @OMA.S_mo_90860.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : exponent 3 ∈ A₂ := by rw [← h]; simp [A₁]
    have hr : (ZMod 2) ⊨ exponent 3 := Theory.realize_sentence_of_mem A₂ hmem
    rw [exponent_iff] at hr
    have := hr 1
    rw [mul_Z, z_Z] at this
    exact absurd this (by decide)
  · exact ⟨Theory.ModelType.of (A₁ ∪ A₂) PUnit.{1}⟩
  · intro M _ _ _
    have hid := (identity_iff (M := M)).mp (Theory.realize_sentence_of_mem A₁ (by simp [A₁]))
    have h3 := (exponent_iff (M := M) 3).mp (Theory.realize_sentence_of_mem A₁ (by simp [A₁]))
    simp only [Sentence.realize_iff]
    rw [triviality_iff, exponent_iff]
    constructor
    · intro ht x; exact ht _
    · intro h2 x
      have e3 := h3 x
      have e2 := h2 x
      simp only [mul] at e3 e2
      rw [e2, hid] at e3
      exact e3
  · intro M _ _ _
    simp only [Sentence.realize_imp]
    rw [triviality_iff, exponent_iff]
    intro ht x; exact ht _
  · intro h
    have := h (ZMod 2)
    simp only [Sentence.realize_imp] at this
    rw [exponent_iff, triviality_iff] at this
    have h1 := this (by intro x; rw [mul_Z, z_Z]; have : ((2 : ℕ) : ZMod 2) = 0 := by decide
                        rw [this, zero_mul]) 1
    rw [z_Z] at h1
    exact absurd h1 (by decide)
