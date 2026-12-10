import OMAStatements.S_mo_499466
import Mathlib

/-!
Proof for mo-499466. The two composites of opposite arrows are opposites of the reflexive
pair identities. A presheaf gives a reflexive graph by functoriality of those identities,
and conversely a reflexive graph is read off the functor obtained by composing the
reflexive pair diagram of its three maps with the double-opposite functor.
-/

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_499466 in
theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨rfl, rfl, fun G => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨F, rfl⟩ v
    constructor
    · change (F.map loopArrow.op ≫ F.map sourceArrow.op) v = v
      rw [← F.map_comp, ← op_comp]
      change F.map (𝟙 _).op v = v
      simp; rfl
    · change (F.map loopArrow.op ≫ F.map targetArrow.op) v = v
      rw [← F.map_comp, ← op_comp]
      change F.map (𝟙 _).op v = v
      simp; rfl
  · refine ⟨unopUnop WalkingReflexivePair ⋙
      reflexivePair (C := Type _) (TypeCat.ofHom G.source) (TypeCat.ofHom G.target)
        (TypeCat.ofHom G.loop) (by ext v; exact (h v).1) (by ext v; exact (h v).2), rfl⟩
