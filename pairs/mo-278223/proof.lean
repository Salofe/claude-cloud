import OMAStatements.S_mo_278223
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_278223

theorem m278_comp {G : Type*} [Group G] (f g : G → G) (hf : Almost f) (hg : Almost g) :
    Almost (f ∘ g) := by
  unfold Almost at *
  set Ef := Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹ with hEf
  set Eg := Set.range fun p : G × G => g (p.1 * p.2) * (g p.1 * g p.2)⁻¹ with hEg
  refine (((hf.prod (hg.image f)).prod hf).image
    (fun q : (G × G) × G => q.1.1 * q.1.2 * q.2)).subset ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  set e := g (x * y) * (g x * g y)⁻¹ with he
  have hge : e * (g x * g y) = g (x * y) := by rw [he]; group
  refine ⟨((f (e * (g x * g y)) * (f e * f (g x * g y))⁻¹, f e),
    f (g x * g y) * (f (g x) * f (g y))⁻¹), ⟨⟨⟨(e, g x * g y), rfl⟩, ⟨e, ⟨(x, y), rfl⟩, rfl⟩⟩,
    ⟨(g x, g y), rfl⟩⟩, ?_⟩
  simp only [Function.comp_apply]
  rw [hge]
  group

theorem m278_sq {G : Type*} [Group G]
    (h : Almost (fun x : G => id x * id x)) :
    (Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).Finite := by
  refine h.subset ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨(b, b⁻¹ * a * b), ?_⟩
  simp only [id]
  group

theorem m278_mul {G : Type*} [Group G]
    (hC : (Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).Finite)
    (f g : G → G) (hf : Almost f) (hg : Almost g) : Almost (fun x => f x * g x) := by
  unfold Almost at *
  refine ((((hf.prod hg).prod hC).prod hC).image
    (fun q : ((G × G) × G) × G => q.1.1.1 * q.1.1.2 * q.1.2 * q.2)).subset ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  set a := f (x * y) * (f x * f y)⁻¹ with ha
  set b := g (x * y) * (g x * g y)⁻¹ with hb
  have hfa : f (x * y) = a * (f x * f y) := by rw [ha]; group
  have hgb : g (x * y) = b * (g x * g y) := by rw [hb]; group
  refine ⟨(((a, b), b⁻¹ * (f x * f y) * b⁻¹⁻¹ * (f x * f y)⁻¹),
      (f x * f y * (f x)⁻¹) * (f x * g x * (f x)⁻¹) * (f x * f y * (f x)⁻¹)⁻¹ *
        (f x * g x * (f x)⁻¹)⁻¹),
    ⟨⟨⟨⟨(x, y), rfl⟩, ⟨(x, y), rfl⟩⟩, ⟨(b⁻¹, f x * f y), rfl⟩⟩,
      ⟨(f x * f y * (f x)⁻¹, f x * g x * (f x)⁻¹), rfl⟩⟩, ?_⟩
  simp only
  rw [hfa, hgb]
  group

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  refine ⟨fun f g hf hg => m278_comp f g hf hg, ⟨fun h => ?_, fun hC f g hf hg => m278_mul hC f g hf hg⟩⟩
  have hid : OMA.S_mo_278223.Almost (id : G → G) := by
    unfold OMA.S_mo_278223.Almost
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro _ ⟨p, rfl⟩
    simp
  exact m278_sq (h id id hid hid)
