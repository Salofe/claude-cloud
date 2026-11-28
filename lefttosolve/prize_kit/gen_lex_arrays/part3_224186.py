import sys
out=[];w=out.append
coef=[1,-9,36,-84,126,-126,84,-36,9,-1]  # (1-X)^9
# recurrence
terms=[]
rc=[9,-36,84,-126,126,-84,36,-9,1]
s='9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ) - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ) - 9 * (a (n - 8) : ℤ) + 1 * (a (n - 9) : ℤ)'
rws=', '.join(['closedQ224186 n (by omega)']+[f'closedQ224186 (n - {i}) (by omega)' for i in range(1,10)])
shows=', '.join(f'show {i} ≤ n by omega' for i in range(1,10))
w(f'''theorem recurrence224186 (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = {s} := by
  have h : ((a n : ℤ) : ℚ) = (({s} : ℤ) : ℚ) := by
    push_cast
    rw [{rws}]
    push_cast [{shows}]
    ring
  exact_mod_cast h
''')
key=' '.join([])
parts=[]
for i,c in enumerate(coef):
    t=f'C {abs(c)} * (PowerSeries.mk F * PowerSeries.X ^ {i})'
    if i==0: parts.append(t)
    else: parts.append(('+ ' if c>0 else '- ')+t)
keyrhs=' '.join(parts)
num='46 * PowerSeries.X + 134 * PowerSeries.X ^ 2 + 250 * PowerSeries.X ^ 3 - 91 * PowerSeries.X ^ 4 + 127 * PowerSeries.X ^ 5 - 84 * PowerSeries.X ^ 6 + 36 * PowerSeries.X ^ 7 - 9 * PowerSeries.X ^ 8 + 1 * PowerSeries.X ^ 9'
numc=[46,134,250,-91,127,-84,36,-9,1]
nparts=[]
for i,c in enumerate(numc):
    t=f'C {abs(c)} * PowerSeries.X ^ {i+1}'
    if i==0: nparts.append(t)
    else: nparts.append(('+ ' if c>0 else '- ')+t)
numrhs=' '.join(nparts)
facts=[]
for i in range(10):
    facts.append(f'show {i} ≤ j + 10 by omega')
    facts.append(f'show j + 10 - {i} = j + {10-i} by omega')
for i in range(1,10):
    facts.append(f'show ¬ (j + 10 = {i}) by omega')
for i in range(1,11):
    facts.append(f'show ¬ (j + {i} = 0) by omega')
facts.append('show ¬ (j + 10 = 0) by omega')
factstr=',\n      '.join(facts)
crw=', '.join(f'closedQ224186 (j + {i}) (by omega)' for i in range(10,0,-1))
w(f'''open PowerSeries in
theorem gen_fun224186 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  unfold G
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - PowerSeries.X) ^ 9 =
      {keyrhs} := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : ({num} : ℚ⟦X⟧) =
      {numrhs} := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 10
  · interval_cases k <;> norm_num [hF, closedQ224186]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp only [{factstr},
      if_true, if_false, hF]
    rw [{crw}]
    push_cast
    ring
''')
open(sys.argv[1],'w').write('\n'.join(out))
