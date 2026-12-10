import OMAStatements.S_mo_278223
import Mathlib

/-! Almost homomorphisms of a group (finitely many multiplicative errors).
Composition: the error of `f ∘ g` is `d₁ * f e * d₂` with `d₁, d₂` errors of `f` and `e` an
error of `g`. Pointwise products: if the commutator set `K` is finite then every conjugate
`a b a⁻¹` lies in `K * b`, and the error of `f * g` is `d * k₃ * k₁ * e * k₂`; conversely with
`f = g = id`, the error of `x ↦ x * x` at `(b, b⁻¹ a b)` is the commutator `a b a⁻¹ b⁻¹`. -/

namespace OMA.Helpers

theorem eudoxus278223_comp {G : Type*} [Group G] (f g : G → G)
    (hf : OMA.S_mo_278223.Almost f) (hg : OMA.S_mo_278223.Almost g) :
    OMA.S_mo_278223.Almost (f ∘ g) := by
  unfold OMA.S_mo_278223.Almost at *
  set Ef := Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹
  set Eg := Set.range fun p : G × G => g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
  have hfin : ((fun q : G × G × G => q.1 * f q.2.1 * q.2.2) '' (Ef ×ˢ Eg ×ˢ Ef)).Finite :=
    (hf.prod (hg.prod hf)).image _
  refine hfin.subset ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  set e := g (x * y) * (g x * g y)⁻¹ with he
  have hgxy : g (x * y) = e * (g x * g y) := by rw [he]; group
  refine ⟨(f (e * (g x * g y)) * (f e * f (g x * g y))⁻¹, e,
    f (g x * g y) * (f (g x) * f (g y))⁻¹), ⟨⟨(e, g x * g y), rfl⟩, ⟨(x, y), rfl⟩,
    ⟨(g x, g y), rfl⟩⟩, ?_⟩
  simp only [Function.comp, hgxy]
  group

theorem eudoxus278223_conj {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b := by group

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  refine ⟨fun f g hf hg => eudoxus278223_comp f g hf hg, ?_, ?_⟩
  · intro h
    have hid : OMA.S_mo_278223.Almost (fun x : G => x) := by
      unfold OMA.S_mo_278223.Almost
      refine (Set.finite_singleton (1 : G)).subset ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      simp
    have hsq := h _ _ hid hid
    unfold OMA.S_mo_278223.Almost at hsq
    refine hsq.subset ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨(b, b⁻¹ * a * b), ?_⟩
    simp only
    group
  · intro hK f g hf hg
    unfold OMA.S_mo_278223.Almost at *
    set K := Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
    set Ef := Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹
    set Eg := Set.range fun p : G × G => g (p.1 * p.2) * (g p.1 * g p.2)⁻¹
    have hfin : ((fun q : G × G × G × G × G => q.1 * q.2.1 * q.2.2.1 * q.2.2.2.1 * q.2.2.2.2) ''
        (Ef ×ˢ K ×ˢ K ×ˢ Eg ×ˢ K)).Finite :=
      (hf.prod (hK.prod (hK.prod (hg.prod hK)))).image _
    refine hfin.subset ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    set d := f (x * y) * (f x * f y)⁻¹
    set e := g (x * y) * (g x * g y)⁻¹
    have hfxy : f (x * y) = d * (f x * f y) := by simp only [d]; group
    have hgxy : g (x * y) = e * (g x * g y) := by simp only [e]; group
    set k1 := f y * e * (f y)⁻¹ * e⁻¹
    set k2 := f y * g x * (f y)⁻¹ * (g x)⁻¹
    set w := k1 * e * k2
    set k3 := f x * w * (f x)⁻¹ * w⁻¹
    refine ⟨(d, k3, k1, e, k2), ⟨⟨(x, y), rfl⟩, ⟨(f x, w), rfl⟩, ⟨(f y, e), rfl⟩,
      ⟨(x, y), rfl⟩, ⟨(f y, g x), rfl⟩⟩, ?_⟩
    simp only [hfxy, hgxy, k3, w, k1, k2]
    group
