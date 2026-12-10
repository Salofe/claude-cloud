import OMAStatements.S_mo_418696

namespace OMA.Helpers

theorem mo418696_main {R : Type*} [Ring R] [StarRing R] [Nontrivial R] (s t : R)
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    (∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ s*t - Q*(t*s) = 0) ∧
    ¬ ∃ q : R, (∀ x : R, q*x = x*q) ∧ s*t - q*(t*s) = 0 := by
  have hts : star t * s = 0 := by
    have := congrArg star hst
    rwa [star_mul, star_star, star_zero] at this
  have r1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have r2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have r3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have r4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s * t * star s * star t + t * s * star t * star s + 1
      - s * t * star t * star s - t * s * star s * star t, ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_add, star_sub, star_mul, star_one, star_star, mul_assoc]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, r1, r2, r3, r4,
      hs, ht, hst, hts, mul_zero, zero_mul]
    abel
  · simp only [add_mul, sub_mul, one_mul, mul_assoc, r1, r2, r3, r4, hs, ht, hst, hts,
      mul_zero, mul_one]
    abel
  · rintro ⟨q, hq, he⟩
    have he' : s * t = q * (t * s) := sub_eq_zero.mp he
    have h1 : star t * (star s * (s * t)) = 1 := by rw [r1, ht]
    have h2 : star s * (q * (t * s)) = 0 := by
      rw [← mul_assoc, ← hq, mul_assoc, r3, mul_zero]
    rw [he', h2, mul_zero] at h1
    exact zero_ne_one h1

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  exact OMA.Helpers.mo418696_main s t hs ht hst
