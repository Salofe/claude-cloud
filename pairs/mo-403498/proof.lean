import OMAStatements.S_mo_403498
import Mathlib

/-! For a term `t` and a clean target `c`, `isF t ρ c` is a flat formula saying `t = c`: every
`op` or function node gets fresh existential variables naming its arguments, so `op` is only ever
applied to a variable. Atomic formulas are then rewritten as `∃ z, t = z ∧ u = z` and
`∃ w, ⋀ tᵢ = wᵢ ∧ R w`; connectives and quantifier blocks are handled by induction. -/

namespace OMA.Helpers

open OMA.S_mo_403498

def ren403498 {F : ℕ → Type} {V W : Type} (ρ : V → W) : T F V → T F W
  | .var x => .var (ρ x)
  | .app g ts => .app g (fun i => ren403498 ρ (ts i))
  | .op t => .op (ren403498 ρ t)

def fold403498 {F P : ℕ → Type} {W : Type} :
    (n : ℕ) → (Fin n → Form F P W) → Form F P W → Form F P W
  | 0, _, b => b
  | n + 1, φ, b => .conj (φ 0) (fold403498 n (fun i => φ i.succ) b)

def isF403498 {F P : ℕ → Type} {V : Type} : T F V → (W : Type) → (V → W) → T F W → Form F P W
  | .var x, _, ρ, c => .eq (.var (ρ x)) c
  | .op s, W, ρ, c => .ex 1 (.conj (isF403498 s (Fin 1 ⊕ W) (Sum.inr ∘ ρ) (.var (Sum.inl 0)))
      (.eq (.op (.var (Sum.inl 0))) (ren403498 Sum.inr c)))
  | @T.app _ _ k g ts, W, ρ, c => .ex k (fold403498 k
      (fun i => isF403498 (ts i) (Fin k ⊕ W) (Sum.inr ∘ ρ) (.var (Sum.inl i)))
      (.eq (.app g (fun i => .var (Sum.inl i))) (ren403498 Sum.inr c)))

variable {F P : ℕ → Type} {D : Type}

theorem ren403498_val {V W : Type} (A : ∀ k, F k → (Fin k → D) → D) (f : D → D) (ρ : V → W)
    (t : T F V) (w : W → D) : (ren403498 ρ t).val A f w = t.val A f (w ∘ ρ) := by
  induction t with
  | var x => rfl
  | app g ts ih => simp only [ren403498, T.val, ih]
  | op t ih => simp only [ren403498, T.val, ih]

theorem ren403498_clean {V W : Type} (ρ : V → W) (t : T F V) (h : t.clean) :
    (ren403498 ρ t).clean := by
  induction t with
  | var x => trivial
  | app g ts ih => exact fun i => ih i (h i)
  | op t ih => exact h.elim

theorem clean403498_flat {V : Type} (t : T F V) (h : t.clean) : t.flat := by
  induction t with
  | var x => trivial
  | app g ts ih => exact fun i => ih i (h i)
  | op t ih => exact h.elim

theorem fold403498_sat {W : Type} (A : ∀ k, F k → (Fin k → D) → D)
    (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) (w : W → D) :
    ∀ (n : ℕ) (φ : Fin n → Form F P W) (b : Form F P W),
      (fold403498 n φ b).sat A R f w ↔ (∀ i, (φ i).sat A R f w) ∧ b.sat A R f w
  | 0, φ, b => by simp [fold403498]
  | n + 1, φ, b => by
      simp only [fold403498, Form.sat, fold403498_sat A R f w n, Fin.forall_fin_succ, and_assoc]

theorem fold403498_flat {W : Type} :
    ∀ (n : ℕ) (φ : Fin n → Form F P W) (b : Form F P W),
      (∀ i, (φ i).flat) → b.flat → (fold403498 n φ b).flat
  | 0, φ, b, _, hb => hb
  | n + 1, φ, b, hφ, hb => ⟨hφ 0, fold403498_flat n _ b (fun i => hφ i.succ) hb⟩

theorem isF403498_flat {V : Type} (t : T F V) :
    ∀ (W : Type) (ρ : V → W) (c : T F W), c.clean → (isF403498 (P := P) t W ρ c).flat := by
  induction t with
  | var x => intro W ρ c hc; exact ⟨trivial, clean403498_flat c hc⟩
  | app g ts ih =>
    intro W ρ c hc
    exact fold403498_flat _ _ _ (fun i => ih i _ _ _ trivial)
      ⟨fun i => trivial, clean403498_flat _ (ren403498_clean _ c hc)⟩
  | op s ih =>
    intro W ρ c hc
    exact ⟨ih _ _ _ trivial, trivial, clean403498_flat _ (ren403498_clean _ c hc)⟩

theorem isF403498_sat {V : Type} (A : ∀ k, F k → (Fin k → D) → D)
    (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) (t : T F V) :
    ∀ (W : Type) (ρ : V → W) (c : T F W) (w : W → D),
      (isF403498 (P := P) t W ρ c).sat A R f w ↔ t.val A f (w ∘ ρ) = c.val A f w := by
  induction t with
  | var x => intro W ρ c w; rfl
  | app g ts ih =>
    intro W ρ c w
    simp only [isF403498, Form.sat, fold403498_sat, ih, T.val, ren403498_val]
    constructor
    · rintro ⟨ws, hws, hc⟩
      have : (fun i => (ts i).val A f (w ∘ ρ)) = ws := funext fun i => by
        have := hws i; simpa [Function.comp_def] using this
      rw [this]; simpa [Function.comp_def] using hc
    · intro h
      refine ⟨fun i => (ts i).val A f (w ∘ ρ), fun i => ?_, ?_⟩
      · simp [Function.comp_def]
      · simpa [Function.comp_def] using h
  | op s ih =>
    intro W ρ c w
    simp only [isF403498, Form.sat, ih, T.val, ren403498_val]
    constructor
    · rintro ⟨w1, h1, h2⟩
      have e : s.val A f (w ∘ ρ) = w1 0 := by simpa [Function.comp_def] using h1
      rw [e]; simpa [Function.comp_def] using h2
    · intro h
      refine ⟨fun _ => s.val A f (w ∘ ρ), ?_, ?_⟩
      · simp [Function.comp_def]
      · simpa [Function.comp_def] using h

theorem main403498 {V : Type} (p : Form F P V) : ∃ q : Form F P V, q.flat ∧
    ∀ (D : Type) (A : ∀ k, F k → (Fin k → D) → D) (R : ∀ k, P k → (Fin k → D) → Prop)
      (f : D → D) (v : V → D), q.sat A R f v ↔ p.sat A R f v := by
  induction p with
  | eq t u =>
    refine ⟨.ex 1 (.conj (isF403498 t _ Sum.inr (.var (Sum.inl 0)))
      (isF403498 u _ Sum.inr (.var (Sum.inl 0)))),
      ⟨isF403498_flat t _ _ _ trivial, isF403498_flat u _ _ _ trivial⟩, ?_⟩
    intro D A R f v
    simp only [Form.sat, isF403498_sat, Sum.elim_comp_inr, T.val, Sum.elim_inl]
    constructor
    · rintro ⟨w, h1, h2⟩; rw [h1, h2]
    · intro h; exact ⟨fun _ => t.val A f v, rfl, h.symm⟩
  | rel r ts =>
    rename_i k
    refine ⟨.ex k (fold403498 k (fun i => isF403498 (ts i) _ Sum.inr (.var (Sum.inl i)))
      (.rel r (fun i => .var (Sum.inl i)))),
      fold403498_flat _ _ _ (fun i => isF403498_flat _ _ _ _ trivial) (fun i => trivial), ?_⟩
    intro D A R f v
    simp only [Form.sat, fold403498_sat, isF403498_sat, Sum.elim_comp_inr, T.val, Sum.elim_inl]
    constructor
    · rintro ⟨w, h1, h2⟩
      have : (fun i => (ts i).val A f v) = w := funext h1
      rw [this]; exact h2
    · intro h; exact ⟨fun i => (ts i).val A f v, fun i => rfl, h⟩
  | neg p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.neg q, hq, fun D A R f v => by simp only [Form.sat, hs]⟩
  | conj p p' ih ih' =>
    obtain ⟨q, hq, hs⟩ := ih
    obtain ⟨q', hq', hs'⟩ := ih'
    exact ⟨.conj q q', ⟨hq, hq'⟩, fun D A R f v => by simp only [Form.sat, hs, hs']⟩
  | ex k p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.ex k q, hq, fun D A R f v => by simp only [Form.sat, hs]⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_403498.main := by
  intro F P V p
  exact OMA.Helpers.main403498 p
