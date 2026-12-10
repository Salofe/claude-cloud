import OMAStatements.S_mo_323554
import Mathlib

/-! Counterexample with `k = 0`: `a = 1` and `b x = 1/(1+x²)`. Then `|a - b| ≤ 1`, but for
`u = id` the `b`-length of `du` is `√(1+x²)`, unbounded, while its `a`-length is `1`. -/

namespace OMA.Helpers

open OMA.S_mo_323554

noncomputable def metric323554 (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

theorem metric323554_pos (x : ℝ) : 0 < metric323554 x := by
  unfold metric323554; positivity

theorem metric323554_le (x : ℝ) : metric323554 x ≤ 1 := by
  unfold metric323554
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]

theorem len323554_b (x : ℝ) :
    tensorLength metric323554 1 (tensorDer metric323554 0 1 (fun y => y)) x =
      Real.sqrt (1 + x ^ 2) := by
  simp [tensorLength, tensorDer, metric323554]

theorem len323554_a (x : ℝ) :
    tensorLength (fun _ => (1:ℝ)) 1 (tensorDer (fun _ => (1:ℝ)) 0 1 (fun y => y)) x = 1 := by
  simp [tensorLength, tensorDer]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_323554 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323554.main) := by
  intro h
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) metric323554 := by
    unfold metric323554
    exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2))
      (fun x => by positivity)
  obtain ⟨C, hC, h1, -⟩ := h (fun _ => 1) metric323554 contDiff_const hb
    (fun x => ⟨one_pos, metric323554_pos x⟩) 0 ⟨1, fun j hj x => by
      have hj0 : j = 0 := by omega
      subst hj0
      have h0 := metric323554_pos x
      have h1 := metric323554_le x
      simp only [tensorLength, tensorDer]
      simp only [div_one, Real.sqrt_one, one_pow, one_mul]
      rw [abs_le]; constructor <;> linarith⟩
  have := (h1 (fun y => y) contDiff_id 1 le_rfl le_rfl C).1
  rw [len323554_b, len323554_a, mul_one] at this
  have hlt : C < Real.sqrt (1 + C ^ 2) := by
    rw [Real.lt_sqrt hC.le]; linarith
  linarith
