import OMAStatements.S_mo_455424
import Mathlib

/-!
Proof for mo-455424. A product functor restricts to an action on the nat-to-nat maps
and is nonempty via the image of a point. Conversely an action whose decoding pair is a
bijection sends constant maps to constant maps (compose with both decodings of a common
preimage), which lets us define the functor on maps out of the singleton through any
base point; functoriality is checked in all eight cases, and uniqueness follows by
factoring a map out of the singleton through the natural numbers.
-/

namespace OMA.Helpers
open OMA.S_mo_455424

def mk455424 {X : Type} (act : (ℕ → ℕ) → X → X) (x0 : X) : Maps X :=
  @fun A B => match A, B with
  | .unit, .unit => fun _ _ => ()
  | .unit, .nat => fun f _ => act (fun _ => f ()) x0
  | .nat, .unit => fun _ _ => ()
  | .nat, .nat => fun f => act f

theorem const455424 {X : Type} (act : (ℕ → ℕ) → X → X)
    (hcomp : ∀ f g, act (g ∘ f) = act g ∘ act f)
    (hbij : Function.Bijective (fun x => (act fstCode x, act sndCode x))) (n : ℕ) (x y : X) :
    act (fun _ => n) x = act (fun _ => n) y := by
  obtain ⟨z, hz⟩ := hbij.2 (x, y)
  simp only [Prod.mk.injEq] at hz
  rw [← hz.1, ← hz.2]
  have h1 := congrFun (hcomp fstCode (fun _ => n)) z
  have h2 := congrFun (hcomp sndCode (fun _ => n)) z
  simp only [Function.comp_apply] at h1 h2
  rw [← h1, ← h2]
  rfl

end OMA.Helpers

open OMA.Helpers OMA.S_mo_455424 in
theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨F, ⟨⟨hid, hcomp, hbij⟩, hact⟩, -⟩
    subst hact
    refine ⟨⟨F (A := .unit) (B := .nat) (fun _ => 0) ()⟩, hid .nat, ?_, hbij⟩
    intro f g
    exact hcomp .nat .nat .nat f g
  · rintro ⟨⟨x0⟩, hid, hcomp, hbij⟩
    have hc := const455424 act hcomp hbij
    refine ⟨mk455424 act x0, ⟨⟨?_, ?_, hbij⟩, rfl⟩, ?_⟩
    · intro A
      cases A
      · funext u; rfl
      · exact hid
    · intro A B C f g
      cases A <;> cases B <;> cases C <;> funext x
      · rfl
      · rfl
      · rfl
      · show act (fun _ => g (f ())) x0 = act g (act (fun _ => f ()) x0)
        rw [← Function.comp_apply (f := act g), ← hcomp]
        rfl
      · rfl
      · show act (fun _ => g ()) x = act (fun _ => g ()) x0
        exact hc _ _ _
      · rfl
      · show act (g ∘ f) x = act g (act f x)
        rw [hcomp]; rfl
    · rintro G ⟨⟨hGid, hGcomp, -⟩, hGact⟩
      have key : ∀ (A B : Obj) (f : source A → source B) (x : target X A),
          G (A := A) (B := B) f x = mk455424 act x0 (A := A) (B := B) f x := by
        intro A B f x
        cases A <;> cases B
        · rfl
        · have e := congrFun (hGcomp .unit .nat .nat (fun _ => 0) (fun m => f ())) x
          have e2 : G (A := .nat) (B := .nat) (fun _ => f ()) = act (fun _ => f ()) := by
            rw [hGact]
          simp only [Function.comp_apply] at e
          change G (A := .unit) (B := .nat) (fun _ => f ()) x = _ at e
          rw [show (fun _ : Unit => f ()) = f from rfl] at e
          rw [e, e2]
          exact hc _ _ _
        · rfl
        · rw [hGact]; rfl
      refine @funext Obj _ _ _ (fun A => ?_)
      refine @funext Obj _ _ _ (fun B => ?_)
      funext f x
      exact key A B f x
