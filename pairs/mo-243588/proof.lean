import OMAStatements.S_mo_243588

open OMA.S_mo_243588

namespace OMA.Helpers

set_option maxHeartbeats 0 in
theorem bsh243588_invar (a b : Fin 5 → ℝ) (p q r s : ℝ) (hd : (p*s - q*r)^2 = 1)
    (h : ∀ x y : ℝ, (∑ i : Fin 5, b i * x^i.val * y^(4-i.val)) =
      ∑ i : Fin 5, a i * (p*x+q*y)^i.val * (r*x+s*y)^(4-i.val)) :
    (12*b 4*b 0 - 3*b 3*b 1 + b 2^2 = (12*a 4*a 0 - 3*a 3*a 1 + a 2^2)) ∧
    (72*b 4*b 2*b 0 + 9*b 3*b 2*b 1 - 27*b 4*b 1^2 - 27*b 0*b 3^2 - 2*b 2^3 = (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3)) := by
  have e0 := h 0 1
  have e4 := h 1 0
  have e1 := h 1 1
  have em := h (-1) 1
  have e2 := h 2 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at e0 e4 e1 em e2
  norm_num at e0 e4 e1 em e2
  simp only [show (Fin.succ 2 : Fin 5) = 3 from rfl, show ((Fin.succ 2).succ : Fin 5) = 4 from rfl]
    at e0 e4 e1 em e2
  have hb0 : b 0 = (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) := by linear_combination e0
  have hb4 : b 4 = (a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0) := by linear_combination e4
  have hb2 : b 2 = (((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) + (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0))/2 - (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) - (a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0)) := by linear_combination (e1 + em)/2 - e0 - e4
  have hb3 : b 3 = (((a 0 * (2*p+q)^0 * (2*r+s)^4 + a 1 * (2*p+q)^1 * (2*r+s)^3 + a 2 * (2*p+q)^2 * (2*r+s)^2 + a 3 * (2*p+q)^3 * (2*r+s)^1 + a 4 * (2*p+q)^4 * (2*r+s)^0) - (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) - 4*(((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) + (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0))/2 - (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) - (a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0)) - 16*(a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0) - ((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) - (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0)))/6) := by
    linear_combination (e2 - e0 - 4*((e1 + em)/2 - e0 - e4) - 16*e4 - (e1 - em))/6
  have hb1 : b 1 = (((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) - (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0))/2 - (((a 0 * (2*p+q)^0 * (2*r+s)^4 + a 1 * (2*p+q)^1 * (2*r+s)^3 + a 2 * (2*p+q)^2 * (2*r+s)^2 + a 3 * (2*p+q)^3 * (2*r+s)^1 + a 4 * (2*p+q)^4 * (2*r+s)^0) - (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) - 4*(((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) + (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0))/2 - (a 0 * q^0 * s^4 + a 1 * q^1 * s^3 + a 2 * q^2 * s^2 + a 3 * q^3 * s^1 + a 4 * q^4 * s^0) - (a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0)) - 16*(a 0 * p^0 * r^4 + a 1 * p^1 * r^3 + a 2 * p^2 * r^2 + a 3 * p^3 * r^1 + a 4 * p^4 * r^0) - ((a 0 * (p+q)^0 * (r+s)^4 + a 1 * (p+q)^1 * (r+s)^3 + a 2 * (p+q)^2 * (r+s)^2 + a 3 * (p+q)^3 * (r+s)^1 + a 4 * (p+q)^4 * (r+s)^0) - (a 0 * (-p+q)^0 * (-r+s)^4 + a 1 * (-p+q)^1 * (-r+s)^3 + a 2 * (-p+q)^2 * (-r+s)^2 + a 3 * (-p+q)^3 * (-r+s)^1 + a 4 * (-p+q)^4 * (-r+s)^0)))/6)) := by linear_combination (e1 - em)/2 - hb3
  rw [hb0, hb1, hb2, hb3, hb4]
  constructor
  · linear_combination ((p*s-q*r)^2 + 1) * (12*a 4*a 0 - 3*a 3*a 1 + a 2^2) * hd
  · linear_combination ((p*s-q*r)^4 + (p*s-q*r)^2 + 1) * (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3) * hd

theorem bsh243588_generic {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Form n → ℝ)
    (d e : ι → ℕ) (D : ℕ) (hs : system f d) (hde : ∀ i, 0 < d i ∧ 0 < e i ∧ d i * e i = D) :
    (∀ a b, Related a b → height f e b = height f e a) ∧
    (∀ (t : ℝ) a, height f e (fun j => t * a j) = |t| ^ D * height f e a) ∧
    (∀ a (T : ℝ), 0 ≤ T → (height f e a ≤ T ^ D ↔ ∀ i, |f i a| ≤ T ^ (d i))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    unfold height
    apply Finset.sup'_congr Finset.univ_nonempty rfl
    intro i _
    rw [hs.1 i a b hab]
  · intro t a
    unfold height
    have hterm : ∀ i, |f i (fun j => t * a j)| ^ (e i) = |t| ^ D * |f i a| ^ (e i) := by
      intro i
      rw [hs.2 i t a, abs_mul, abs_pow, mul_pow, ← pow_mul, (hde i).2.2]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      rw [hterm]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => |f i a| ^ e i) hi) (by positivity)
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |f i a| ^ e i)
      rw [hjeq, ← hterm]
      exact Finset.le_sup' (fun i => |f i (fun j => t * a j)| ^ e i) hj
  · intro a T hT
    unfold height
    rw [Finset.sup'_le_iff]
    apply forall_congr'
    intro i
    simp only [Finset.mem_univ, true_implies]
    rw [← (hde i).2.2, pow_mul]
    exact pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (hde i).2.1.ne'

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_243588.main := by
  refine ⟨fun f d e D hs hde _ => OMA.Helpers.bsh243588_generic f d e D hs hde, ⟨?_, ?_⟩, ?_⟩
  · intro i a b hab
    obtain ⟨p, q, r, s, hdet, hv⟩ := hab
    have hd : (p * s - q * r) ^ 2 = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
    have key := OMA.Helpers.bsh243588_invar a b p q r s hd (fun x y => hv x y)
    cases i
    · exact key.1
    · show J b / 2 = J a / 2
      unfold J
      rw [key.2]
  · intro i t a
    cases i
    · show I (fun j => t * a j) = t ^ 2 * I a
      unfold I; ring
    · show J (fun j => t * a j) / 2 = t ^ 3 * (J a / 2)
      unfold J; ring
  · intro a
    unfold height
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      cases i
      · exact le_max_left _ _
      · show |J a / 2| ^ 2 ≤ _
        rw [sq_abs, div_pow]; norm_num
    · apply max_le
      · exact Finset.le_sup' (fun i => |quartic i a| ^ (if i then 2 else 3)) (Finset.mem_univ false)
      · have := Finset.le_sup' (fun i => |quartic i a| ^ (if i then 2 else 3)) (Finset.mem_univ true)
        refine le_trans (le_of_eq ?_) this
        show J a ^ 2 / 4 = |J a / 2| ^ 2
        rw [sq_abs, div_pow]; norm_num
