import OMAStatements.S_mo_324068

/-!
Proof for mo-324068. An isometry `g` maps the configuration `p` to a configuration with the same
distance matrix, so `g ∘ p = p` by uniqueness of the realization. Then every `x` has the same
distances to the landmarks as `g x`, so `g x = x` by the resolving property: the isometry group is
trivial. Every subgroup is then a one-point space, which is connected in every topology.
-/

namespace OMA.Helpers

theorem m324068_iso_trivial {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n → X)
    (h1 : ∀ q : Fin n → X, (∀ i j, dist (q i) (q j) = dist (p i) (p j)) → q = p)
    (h2 : ∀ x y : X, (∀ i, dist x (p i) = dist y (p i)) → x = y) (g : X ≃ᵢ X) : g = 1 := by
  have hq : (fun i => g (p i)) = p := h1 _ (fun i j => g.dist_eq _ _)
  ext x
  apply h2
  intro i
  have : g (p i) = p i := congrFun hq i
  calc dist (g x) (p i) = dist (g x) (g (p i)) := by rw [this]
    _ = dist x (p i) := g.dist_eq _ _
    _ = dist ((1 : X ≃ᵢ X) x) (p i) := rfl

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324068.main := by
  intro X _ n p h1 h2 H _
  have : Subsingleton H := ⟨fun a b => Subtype.ext
    ((OMA.Helpers.m324068_iso_trivial p h1 h2 a).trans
      (OMA.Helpers.m324068_iso_trivial p h1 h2 b).symm)⟩
  exact { isPreconnected_univ := Set.subsingleton_of_subsingleton.isPreconnected,
          toNonempty := ⟨1⟩ }
