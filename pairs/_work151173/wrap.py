import sys
K=int(sys.argv[1]); target=sys.argv[2]  # target decl expression
print(f'''
open OMA.Helpers in
theorem OMA.solution : {target} := by
  refine ⟨sgpEps, sgpEps_pm, sgpEps_zero, ?_⟩
  intro m
  have hP : (∏ k ∈ Finset.Icc 1 {K}, signedFactorX k (sgpEps k)) = ∏ k ∈ Finset.Icc 1 {K}, sgpF k := rfl
  rw [hP, coeff_X_pow_mul']
  split_ifs with h
  · rcases sgp_all (m - {K}) with h1 | h1 | h1 <;> simp [h1]
  · simp
''')
