import OMAStatements.S_mo_324068
import Mathlib

namespace OMA.Helpers

theorem m324_trivial {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n → X)
    (hrig : ∀ q : Fin n → X, (∀ i j, dist (q i) (q j) = dist (p i) (p j)) → q = p)
    (hres : ∀ x y : X, (∀ i, dist x (p i) = dist y (p i)) → x = y) (g : X ≃ᵢ X) : g = 1 := by
  have hgp : (fun i => g (p i)) = p := hrig _ fun i j => g.dist_eq _ _
  ext x
  refine hres _ _ fun i => ?_
  have : g (p i) = p i := congrFun hgp i
  show dist (g x) (p i) = dist x (p i)
  conv_lhs => rw [← this]
  exact g.dist_eq _ _

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p hrig hres H _
  haveI : Subsingleton H := ⟨fun a b => Subtype.ext
    ((m324_trivial p hrig hres a.1).trans (m324_trivial p hrig hres b.1).symm)⟩
  haveI : Nonempty H := ⟨1⟩
  infer_instance
