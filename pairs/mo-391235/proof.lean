import OMAStatements.S_mo_391235

theorem OMA.solution : type_of% @OMA.S_mo_391235.main := by
  intro G W R K _ _ _ _ N p n hp x hx χ ht s hs hn u v b d
  have hD : ((n (u * v) : G)) * (((d : N) : G)) = (n u : G) * (n v : G) := by
    show (n (u * v) : G) * (((n (u * v))⁻¹ * (n u * n v) : N) : G) = _
    push_cast
    group
  have hL : ((n (u * v) : G) * ((d : N) : G)) * x b 1 *
      ((n (u * v) : G) * ((d : N) : G))⁻¹ = x ((u * v) • b) (s (u * v) b * ((χ b d : K) * 1)) := by
    rw [← hn, ← ht]
    group
  have hR : ((n u : G) * (n v : G)) * x b 1 * ((n u : G) * (n v : G))⁻¹ =
      x (u • (v • b)) (s u (v • b) * (s v b * 1)) := by
    rw [← hn, ← hn]
    group
  rw [hD, hR, mul_smul] at hL
  have key : s (u * v) b * (χ b d : K) = s u (v • b) * s v b := by
    have := hx _ hL
    simpa using this.symm
  refine ⟨key, ?_⟩
  have hsq : ∀ w c, s w c * s w c = 1 := by
    intro w c
    rcases hs w c with h | h <;> rw [h] <;> norm_num
  have hχ : (χ b d : K) = s (u * v) b * (s u (v • b) * s v b) := by
    rw [← key, ← mul_assoc, hsq, one_mul]
  rw [hχ]
  rcases hs (u * v) b with h1 | h1 <;> rcases hs u (v • b) with h2 | h2 <;>
    rcases hs v b with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
