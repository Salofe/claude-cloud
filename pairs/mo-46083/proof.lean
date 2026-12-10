import OMAStatements.S_mo_46083
import Mathlib

/-! Part one: adjoin to `C` one object `p` with `Hom(p, x) = Hom(c₀, x)`, `Hom(x, p) = ∅` and
`End p = 1`; sending `p ↦ c₀` is a reflection, and `p` is isomorphic to no old object. The converse
takes `r p`. Part two: in a finite chain a subset is reflective iff it contains `⊤` (reflector
`a ↦ min {b ∈ s | a ≤ b}`), so reflective subsets correspond to subsets of the non-top elements. -/

open CategoryTheory
universe u v
namespace OMA.Helpers


def Ext46083 {C : Type u} (_c0 : C) : Type u := Option C

variable {C : Type u} [Category.{v} C] (c0 : C)

def hom46083 : Option C → Option C → Type v
  | some a, some b => a ⟶ b
  | none, some b => c0 ⟶ b
  | none, none => PUnit
  | some _, none => PEmpty

def id46083 : (X : Option C) → hom46083 c0 X X
  | some a => 𝟙 a
  | none => PUnit.unit

def comp46083 : (X Y Z : Option C) → hom46083 c0 X Y → hom46083 c0 Y Z → hom46083 c0 X Z
  | some _, some _, some _, f, g => (f ≫ g : _ ⟶ _)
  | none, some _, some _, f, g => (f ≫ g : _ ⟶ _)
  | none, none, some _, _, g => g
  | none, none, none, _, _ => PUnit.unit
  | some _, some _, none, _, g => PEmpty.elim g
  | some _, none, _, f, _ => PEmpty.elim f
  | none, some _, none, _, g => PEmpty.elim g

instance cat46083 : Category.{v} (Ext46083 c0) where
  Hom X Y := hom46083 c0 X Y
  id X := id46083 c0 X
  comp {X Y Z} f g := comp46083 c0 X Y Z f g
  id_comp {X Y} f := by
    rcases X with _ | a <;> rcases Y with _ | b
    · rfl
    · rfl
    · exact PEmpty.elim f
    · exact Category.id_comp (obj := C) (X := a) f
  comp_id {X Y} f := by
    rcases X with _ | a <;> rcases Y with _ | b
    · rfl
    · exact Category.comp_id (obj := C) (X := c0) (Y := b) f
    · exact PEmpty.elim f
    · exact Category.comp_id (obj := C) (X := a) (Y := b) f
  assoc {W X Y Z} f g h := by
    rcases W with _ | a <;> rcases X with _ | b <;> rcases Y with _ | c <;> rcases Z with _ | d
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | rfl
      | exact Category.assoc (obj := C) (W := a) f g h
      | exact Category.assoc (obj := C) (W := c0) f g h

def incl46083 : C ⥤ Ext46083 c0 where
  obj x := (some x : Option C)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def refl46083 : Ext46083 c0 ⥤ C where
  obj
    | some a => a
    | none => c0
  map {X Y} f := match X, Y, f with
    | some _, some _, f => f
    | none, some _, f => f
    | none, none, _ => 𝟙 c0
    | some _, none, f => PEmpty.elim f
  map_id X := by rcases X with _ | a <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with _ | a <;> rcases Y with _ | b <;> rcases Z with _ | c
    all_goals first
      | exact PEmpty.elim f | exact PEmpty.elim g
      | rfl
      | exact (Category.id_comp (obj := C) (𝟙 c0)).symm
      | exact (Category.id_comp (obj := C) (X := c0) g).symm


def adj46083 : refl46083 c0 ⊣ incl46083 c0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => match X with
        | some _ => Equiv.refl _
        | none => Equiv.refl _
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        rcases X' with _ | a <;> rcases X with _ | b
        · exact (Category.id_comp (obj := C) (X := c0) g).symm
        · rfl
        · exact PEmpty.elim f
        · rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        rcases X with _ | a <;> rfl }

def ff46083 : (incl46083 c0).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem part1_46083 (C : Type u) [Category.{v} C] : Nonempty C ↔
      ∃ (D : Type u) (_ : Category.{v} D) (i : C ⥤ D) (r : D ⥤ C) (p : D),
        Nonempty i.FullyFaithful ∧ Nonempty (r ⊣ i) ∧
        (∀ x : C, IsEmpty (i.obj x ≅ p)) ∧
        (∀ y : D, IsEmpty (y ≅ p) → ∃ x : C, i.obj x = y) := by
  constructor
  · rintro ⟨c0⟩
    refine ⟨Ext46083 c0, cat46083 c0, incl46083 c0, refl46083 c0, (none : Option C),
      ⟨ff46083 c0⟩, ⟨adj46083 c0⟩, fun x => ⟨fun e => PEmpty.elim e.hom⟩, ?_⟩
    intro y hy
    match y, hy with
    | (none : Option C), hy => exact (hy.false (Iso.refl _)).elim
    | (some x : Option C), _ => exact ⟨x, rfl⟩
  · rintro ⟨D, _, i, r, p, -⟩
    exact ⟨r.obj p⟩

open OMA.S_mo_46083 in
theorem refl46083_iff {α : Type} [LinearOrder α] [Fintype α] [OrderTop α] (s : Set α) :
    Reflective s ↔ ⊤ ∈ s := by
  classical
  constructor
  · rintro ⟨r, hr⟩
    have := (hr ⊤ (r ⊤)).mp le_rfl
    have heq : (r ⊤ : α) = ⊤ := top_le_iff.mp this
    rw [← heq]; exact (r ⊤).2
  · intro htop
    have hne : ∀ a : α, (Finset.univ.filter (fun b => b ∈ s ∧ a ≤ b)).Nonempty :=
      fun a => ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop, le_top⟩⟩
    let m : α → α := fun a => (Finset.univ.filter (fun b => b ∈ s ∧ a ≤ b)).min' (hne a)
    have hm : ∀ a, m a ∈ s ∧ a ≤ m a := fun a =>
      (Finset.mem_filter.mp (Finset.min'_mem _ (hne a))).2
    refine ⟨fun a => ⟨m a, (hm a).1⟩, fun a b => ?_⟩
    constructor
    · intro h; exact le_trans (hm a).2 h
    · intro h
      show m a ≤ b.1
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, h⟩)

open OMA.S_mo_46083 in
theorem part2_46083 (α : Type) [LinearOrder α] [Fintype α] [OrderTop α] :
    (∀ s : Set α, Reflective s ↔ ⊤ ∈ s) ∧
      Nonempty ({s : Set α // Reflective s} ≃o Set {x : α // x ≠ ⊤}) := by
  refine ⟨refl46083_iff, ⟨?_⟩⟩
  exact
    { toFun := fun s => {x | x.1 ∈ s.1}
      invFun := fun t => ⟨{a | a = ⊤ ∨ ∃ h : a ≠ ⊤, (⟨a, h⟩ : {x : α // x ≠ ⊤}) ∈ t},
        (refl46083_iff _).mpr (Or.inl rfl)⟩
      left_inv := fun s => by
        apply Subtype.ext
        ext a
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · exact (refl46083_iff _).mp s.2
          · exact h
        · intro h
          by_cases ha : a = ⊤
          · exact Or.inl ha
          · exact Or.inr ⟨ha, h⟩
      right_inv := fun t => by
        ext x
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact absurd h x.2
          · exact h
        · intro h; exact Or.inr ⟨x.2, h⟩
      map_rel_iff' := by
        intro s s'
        simp only [Equiv.coe_fn_mk]
        constructor
        · intro h a ha
          by_cases hat : a = ⊤
          · subst hat; exact (refl46083_iff _).mp s'.2
          · exact h (show (⟨a, hat⟩ : {x : α // x ≠ ⊤}).1 ∈ s.1 from ha)
        · intro h x hx
          exact h hx }

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_46083.main :=
  ⟨fun C _ => OMA.Helpers.part1_46083 C, fun α _ _ _ => OMA.Helpers.part2_46083 α⟩
