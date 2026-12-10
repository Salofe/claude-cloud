import OMAStatements.S_mo_155179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ _ e
  constructor
  · rintro ⟨m, hassoc, hr, hl, he1, he2⟩
    let L : A → (A →+ A) := fun a => AddMonoidHom.mk' (fun b => m a b) (fun b c => hl a b c)
    let R : A → (A →+ A) := fun b => AddMonoidHom.mk' (fun a => m a b) (fun a c => hr a c b)
    refine ⟨Set.range L, fun a => ⟨L a, ⟨a, rfl⟩, he2 a⟩, fun b => ⟨R b, he1 b, ?_⟩⟩
    rintro f ⟨a, rfl⟩ x
    show m a (m x b) = m (m a x) b
    rw [hassoc]
  · rintro ⟨S, hS, hG⟩
    choose F hFS hFe using hS
    choose G hGe hGc using hG
    have key : ∀ a b, F a b = G b a := by
      intro a b
      calc F a b = F a (G b e) := by rw [hGe]
        _ = G b (F a e) := hGc b (F a) (hFS a) e
        _ = G b a := by rw [hFe]
    refine ⟨fun a b => F a b, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      show F (F a b) c = F a (F b c)
      rw [key (F a b) c, key b c, hGc c (F a) (hFS a) b]
    · intro a b c
      show F (a + b) c = F a c + F b c
      rw [key, key a, key b, map_add]
    · intro a b c
      show F a (b + c) = F a b + F a c
      rw [map_add]
    · intro a
      show F e a = a
      rw [key, hGe]
    · intro a
      exact hFe a
