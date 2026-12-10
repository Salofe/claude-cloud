import OMAStatements.S_mo_314276
import Mathlib

namespace OMA.Helpers.Mo314276
open OMA.S_mo_314276

/-- The null direction `(1, e₀)` in `V 1`. -/
def nullDir : V 1 := (1, fun _ => 1)

theorem hasDerivAt_line (t : ℝ) : HasDerivAt (fun s : ℝ => s • nullDir) nullDir t := by
  simpa using (hasDerivAt_id t).smul_const nullDir

theorem deriv_line : deriv (fun s : ℝ => s • nullDir) = fun _ => nullDir := by
  funext t; exact (hasDerivAt_line t).deriv

theorem part1 : ¬ (∀ (n : ℕ), 1 ≤ n → ∀ γ J : ℝ → V n,
    ZeroAcceleration γ →
    (∀ t, deriv γ t ≠ 0 ∧ metric (deriv γ t) (deriv γ t) = 0) →
    ZeroAcceleration J →
    ∃ P N : ℝ → V n, (∀ t, J t = P t + N t) ∧
      (∀ t, ∃ a : ℝ, P t = a • deriv γ t) ∧
      (∀ t, metric (N t) (deriv γ t) = 0)) := by
  intro h
  have hγ : ZeroAcceleration (fun s : ℝ => s • nullDir) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [deriv_line]; exact hasDerivAt_line t
    · rw [deriv_line]; exact hasDerivAt_const t nullDir
  have hJ : ZeroAcceleration (fun _ : ℝ => ((1 : ℝ), (0 : Fin 1 → ℝ))) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have : deriv (fun _ : ℝ => ((1 : ℝ), (0 : Fin 1 → ℝ))) t = 0 := deriv_const t _
      rw [this]; exact hasDerivAt_const t _
    · have : deriv (fun _ : ℝ => ((1 : ℝ), (0 : Fin 1 → ℝ))) = fun _ => 0 := by
        funext s; exact deriv_const s _
      rw [this]; exact hasDerivAt_const t _
  have hnull : ∀ t, deriv (fun s : ℝ => s • nullDir) t ≠ 0 ∧
      metric (deriv (fun s : ℝ => s • nullDir) t) (deriv (fun s : ℝ => s • nullDir) t) = 0 := by
    intro t
    rw [deriv_line]
    refine ⟨fun e => ?_, ?_⟩
    · have := congrArg Prod.fst e; simp [nullDir] at this
    · simp [metric, nullDir]
  obtain ⟨P, N, hJPN, hP, hN⟩ := h 1 le_rfl _ _ hγ hnull hJ
  obtain ⟨a, ha⟩ := hP 0
  have e1 := hN 0
  rw [deriv_line] at ha e1
  have hJ0 := hJPN 0
  -- metric (J 0) nullDir = -1 but also = metric (P 0) nullDir + metric (N 0) nullDir = 0
  have hN0 : N 0 = ((1 : ℝ), (0 : Fin 1 → ℝ)) - a • nullDir := by
    rw [hJ0, ha]; abel
  rw [hN0] at e1
  simp [metric, nullDir] at e1
  linarith

end OMA.Helpers.Mo314276

open OMA.Helpers.Mo314276 in
theorem OMA.solution : type_of% @OMA.S_mo_314276.main := by
  refine ⟨part1, ?_⟩
  intro E _ _ _ v A hAv S q
  have hS : ∀ t, S ≤ (S.comap ((A t : E →ₗ[ℝ] E))) := by
    intro t x hx
    rw [Submodule.mem_comap]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [hAv t]
  refine ⟨fun x y => ?_, fun t => S.mapQ S (A t : E →ₗ[ℝ] E) (hS t), fun t x => rfl, ?_, ?_⟩
  · simp only [q, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_span_singleton, S]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
  · intro C hC
    funext t
    apply Submodule.linearMap_qext
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact hC t x
  · intro J K hJ hK
    refine ⟨fun t => by rw [(hJ t).deriv], fun t => ?_⟩
    rw [(hK t).deriv, map_neg]
    rfl
