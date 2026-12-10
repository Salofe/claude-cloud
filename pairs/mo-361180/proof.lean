import OMAStatements.S_mo_361180
import Mathlib

/-!
Proof for mo-361180. A pointer is determined by the map it evaluates to: a constant slot
and a coordinate slot never give the same function, and two coordinate slots agree only
if their indices agree (test on indicator vectors). For an ordinary cube morphism we
build the pointer slot by slot, choosing the coordinate when there is one. Composition
and identity laws are checked slotwise.
-/

namespace OMA.Helpers
open OMA.S_mo_361180

theorem idx361180 {m : ℕ} {i i' : Fin m} (h : ∀ x : Fin m → Bool, x i = x i') : i = i' := by
  by_contra hne
  have := h (fun t => decide (t = i))
  simp [Ne.symm hne] at this

theorem notconst361180 {m : ℕ} {i : Fin m} {b : Bool} (h : ∀ x : Fin m → Bool, x i = b) :
    False := by
  have h1 := h (fun _ => true)
  have h2 := h (fun _ => false)
  rw [← h1] at h2
  exact Bool.false_ne_true h2

theorem determ361180 {m n : ℕ} (p q : Bool ⊕ Fin n → Bool ⊕ Fin m)
    (hpq : evaluate p = evaluate q) (j : Fin n) : p (.inr j) = q (.inr j) := by
  have h : ∀ x, evaluate p x j = evaluate q x j := fun x => congrFun (congrFun hpq x) j
  simp only [evaluate] at h
  rcases hpj : p (.inr j) with b | i <;> rcases hqj : q (.inr j) with b' | i' <;>
    (try simp only [hpj, hqj, readPointer] at h)
  · have := h (fun _ => true); rw [this]
  · exact (notconst361180 (fun x => (h x).symm)).elim
  · exact (notconst361180 h).elim
  · rw [idx361180 h]

noncomputable def build361180 {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool)) :
    Bool ⊕ Fin n → Bool ⊕ Fin m
  | .inl b => .inl b
  | .inr j => by
    classical
    exact if h : ∃ i, ∀ x, f x j = x i then .inr h.choose else .inl (f (fun _ => false) j)

theorem slot361180 {m n : ℕ} (p : Bool ⊕ Fin n → Bool ⊕ Fin m) (j : Fin n) (i : Fin m)
    (h : ∀ x, evaluate p x j = x i) : p (.inr j) = .inr i := by
  simp only [evaluate] at h
  rcases hpj : p (.inr j) with b | i'
  · simp only [hpj, readPointer] at h
    exact (notconst361180 (fun x => (h x).symm)).elim
  · simp only [hpj, readPointer] at h
    rw [idx361180 h]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_361180 in
theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  classical
  refine ⟨fun m n f => ⟨fun hf => ?_, fun hp => ?_⟩, fun m n k p q hp hq => ⟨?_, ?_⟩,
    fun n => ⟨⟨fun _ => rfl, fun j k x y hjk h1 h2 => ?_⟩, rfl⟩⟩
  · 
    have hev : evaluate (build361180 f) = f := by
      funext x j
      simp only [evaluate, build361180]
      split_ifs with h
      · exact (h.choose_spec x).symm
      · rcases hf.1 j with ⟨b, hb⟩ | hi
        · simp only [readPointer]; rw [hb, hb]
        · exact absurd hi h
    refine ⟨build361180 f, ⟨⟨fun _ => rfl, ?_⟩, hev⟩, ?_⟩
    · intro j k x y hjk hx hy
      simp only [build361180] at hx hy
      split_ifs at hx with h1
      split_ifs at hy with h2
      simp only [Sum.inr.injEq] at hx hy
      subst hx hy
      exact hf.2 j k _ _ hjk h1.choose_spec h2.choose_spec
    · rintro q ⟨⟨hq1, -⟩, hq2⟩
      funext s
      rcases s with b | j
      · rw [hq1]; rfl
      · exact determ361180 q _ (hq2.trans hev.symm) j
  · obtain ⟨p, ⟨hord, hev⟩, -⟩ := hp
    subst hev
    refine ⟨fun j => ?_, fun j k i l hjk hi hl => ?_⟩
    · rcases hpj : p (.inr j) with b | i
      · left; exact ⟨b, fun x => by simp [evaluate, hpj, readPointer]⟩
      · right; exact ⟨i, fun x => by simp [evaluate, hpj, readPointer]⟩
    · exact hord.2 j k i l hjk (slot361180 p j i hi) (slot361180 p k l hl)
  · refine ⟨fun b => by simp [hq.1 b, hp.1 b], fun j k x y hjk h1 h2 => ?_⟩
    simp only [Function.comp_apply] at h1 h2
    rcases hqj : q (.inr j) with b | j'
    · rw [hqj, hp.1] at h1; exact absurd h1 (by simp)
    · rcases hqk : q (.inr k) with b | k'
      · rw [hqk, hp.1] at h2; exact absurd h2 (by simp)
      · rw [hqj] at h1; rw [hqk] at h2
        exact hp.2 j' k' x y (hq.2 j k j' k' hjk hqj hqk) h1 h2
  · funext x j
    simp only [evaluate, Function.comp_apply]
    rcases hqj : q (.inr j) with b | j'
    · simp [hp.1 b, readPointer]
    · simp [readPointer, evaluate]
  · simp only [id] at h1 h2
    simp only [Sum.inr.injEq] at h1 h2
    subst h1 h2; exact hjk
