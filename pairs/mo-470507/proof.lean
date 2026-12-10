import OMAStatements.S_mo_470507
import Mathlib

namespace OMA.Helpers.Mo470507
open OMA.S_mo_470507 ContinuousMap

/-- The one-point compactification of ℕ with the discrete topology. -/
def Disc : Type := OnePoint ℕ

instance : TopologicalSpace Disc := ⊥

instance : DiscreteTopology Disc := ⟨rfl⟩

/-- The identity, viewed as a map into the discrete copy. -/
def toD : OnePoint ℕ → Disc := id

/-- The identity, viewed as a map out of the discrete copy. -/
def ofD : Disc → OnePoint ℕ := id

theorem singleton_clopen (n : ℕ) : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  have : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) = (↑) '' ({n} : Set ℕ) := by
    rw [Set.image_singleton]
  rw [this, OnePoint.isOpen_image_coe]
  exact isOpen_discrete _

theorem preconn_sub (s : Set (OnePoint ℕ)) (hs : IsPreconnected s) : s.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have key : ∀ (n : ℕ) (c : OnePoint ℕ), (n : OnePoint ℕ) ∈ s → c ∈ s → c = n := by
    intro n c hn hc
    have := hs.subset_isClopen (singleton_clopen n) ⟨n, hn, rfl⟩ hc
    simpa using this
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact hab rfl
    | coe m => exact hab (key m _ hb ha)
  | coe n => exact hab (key n _ ha hb).symm

theorem homotopic_eq {Z : Type} [TopologicalSpace Z] {g₀ g₁ : C(Z, OnePoint ℕ)}
    (h : g₀.Homotopic g₁) : g₀ = g₁ := by
  obtain ⟨F⟩ := h
  ext z
  have hs : (Set.range fun t : unitInterval => F (t, z)).Subsingleton :=
    preconn_sub _ (isPreconnected_range (by fun_prop))
  have := hs ⟨0, rfl⟩ ⟨1, rfl⟩
  simpa using this

theorem cont_disc {P : Type} [TopologicalSpace P] [LocallyConnectedSpace P]
    (g : C(P, OnePoint ℕ)) : Continuous (fun p => toD (g p)) := by
  rw [continuous_def]
  intro S _
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  refine ⟨connectedComponent p, fun q hq => ?_, isOpen_connectedComponent, mem_connectedComponent⟩
  have hs : (g '' connectedComponent p).Subsingleton :=
    preconn_sub _ (isPreconnected_connectedComponent.image _ g.continuous.continuousOn)
  have : g q = g p := hs ⟨q, hq, rfl⟩ ⟨p, mem_connectedComponent, rfl⟩
  show toD (g q) ∈ S
  rw [this]; exact hp

def fmap : C(Disc, OnePoint ℕ) := ⟨ofD, continuous_of_discreteTopology⟩

def liftD {P : Type} [TopologicalSpace P] [LocallyConnectedSpace P]
    (g : C(P, OnePoint ℕ)) : C(P, Disc) := ⟨fun p => toD (g p), cont_disc g⟩

theorem tests_P (P : Type) [TopologicalSpace P] [LocallyConnectedSpace P] : Tests fmap P := by
  refine ⟨fun g => ⟨liftD g, ?_⟩, fun h j hhj => ?_⟩
  · have : fmap.comp (liftD g) = g := by ext; rfl
    rw [this]
  · have e := homotopic_eq hhj
    have : h = j := by
      ext p
      exact congrArg (fun k : C(P, OnePoint ℕ) => (k p : OnePoint ℕ)) e
    rw [this]

theorem part1 : ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : C(X,Y)),
    (∀ (P : Type) [TopologicalSpace P] [LocallyConnectedSpace P], Tests f P) ∧
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K), ¬ Tests f K := by
  refine ⟨Disc, OnePoint ℕ, _, _, fmap, fun P _ _ => tests_P P,
    OnePoint ℕ, inferInstance, inferInstance, inferInstance, ?_⟩
  · rintro ⟨h1, -⟩
    obtain ⟨h, hh⟩ := h1 (ContinuousMap.id _)
    have e := homotopic_eq hh
    have hx : ∀ x : OnePoint ℕ, ofD (h x) = x := fun x =>
      congrArg (fun k : C(OnePoint ℕ, OnePoint ℕ) => k x) e
    have hopen : IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) := by
      have : (h : OnePoint ℕ → Disc) ⁻¹' {toD OnePoint.infty} = {OnePoint.infty} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hx'; rw [← hx x, hx']; rfl
        · intro hx'; subst hx'; exact hx _
      rw [← this]
      exact (isOpen_discrete _).preimage h.continuous
    obtain ⟨n, hn⟩ := OnePoint.denseRange_coe.exists_mem_open hopen ⟨_, rfl⟩
    exact OnePoint.coe_ne_infty n hn

end OMA.Helpers.Mo470507

open OMA.Helpers.Mo470507 OMA.S_mo_470507 ContinuousMap in
theorem OMA.solution : type_of% @OMA.S_mo_470507.main := by
  refine ⟨part1, ?_⟩
  intro X Y _ _ f hX hY htest
  obtain ⟨K, _, _, _, i, r, hri⟩ := hX
  obtain ⟨K', _, _, _, i', r', hri'⟩ := hY
  obtain ⟨h, hh⟩ := (htest K').1 r'
  refine ⟨h.comp i', ?_, ?_⟩
  · have hfg : (f.comp (h.comp i')).Homotopic (ContinuousMap.id Y) := by
      rw [← ContinuousMap.comp_assoc]
      exact (hh.comp (Homotopic.refl i')).trans hri'
    have hgfr : ((h.comp i').comp (f.comp r)).Homotopic r := by
      apply (htest K).2
      have := hfg.comp (Homotopic.refl (f.comp r))
      rw [ContinuousMap.id_comp] at this
      simpa only [ContinuousMap.comp_assoc] using this
    have s1 : ((h.comp i').comp f).Homotopic (((h.comp i').comp f).comp (r.comp i)) := by
      have := (Homotopic.refl ((h.comp i').comp f)).comp hri.symm
      rwa [ContinuousMap.comp_id] at this
    refine s1.trans ?_
    have := hgfr.comp (Homotopic.refl i)
    simp only [ContinuousMap.comp_assoc] at this ⊢
    exact this.trans hri
  · rw [← ContinuousMap.comp_assoc]
    exact (hh.comp (Homotopic.refl i')).trans hri'
