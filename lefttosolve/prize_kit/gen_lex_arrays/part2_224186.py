import sys
from math import factorial
D=[46, 502, 2476, 6799, 11332, 11780, 7488, 2670, 410]
out=[]
w=out.append
w('''theorem N_zero224186 : ∀ c : Fin 81, N224186 0 c = if Ut224186 c.val then 1 else 0 := by
  decide +kernel

theorem N_nine224186 : ∀ c : Fin 81, N224186 9 c = 0 := by
  decide +kernel

theorem G_closed224186 (m : ℕ) :
    ∀ c : Fin 81, G224186 m c = ∑ k ∈ range 9, N224186 k c * m.choose k := by
  induction m with
  | zero =>
    intro c
    simp only [G224186, Finset.sum_range_succ, Finset.sum_range_zero, N_zero224186 c]
    simp
  | succ m ih =>
    intro c
    have h1 : G224186 (m + 1) c = ∑ k ∈ range 9,
        (∑ d : Fin 81, if (Ut224186 c.val && Le224186 c.val d.val) then N224186 k d else 0) *
          m.choose k := by
      simp only [G224186]
      rw [Finset.sum_congr rfl fun d _ => (show (if (Ut224186 c.val && Le224186 c.val d.val) then
          G224186 m d else 0) = ∑ k ∈ range 9, (if (Ut224186 c.val && Le224186 c.val d.val) then
          N224186 k d else 0) * m.choose k by
        split_ifs
        · exact ih d
        · simp), Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    have h2 : G224186 (m + 1) c =
        ∑ k ∈ range 9, (N224186 k c + N224186 (k + 1) c) * m.choose k := by
      rw [h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [N_step224186 c ⟨k, Finset.mem_range.mp hk⟩]
    rw [h2]''')
haves=[]
for j in range(8):
    w(f'    have p{j+1} : (m + 1).choose {j+1} = m.choose {j} + m.choose {j+1} := Nat.choose_succ_succ\' m {j}')
w('''    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4, p5, p6, p7, p8,
      Nat.choose_zero_right, N_nine224186 c]
    ring
''')
facts=' ∧\n    '.join(f'(∑ c : Fin 81, N224186 {k} c) = {D[k]}' for k in range(9))
w(f'''theorem D_facts224186 :
    {facts} := by
  decide +kernel
''')
rhs=' + '.join(f'{D[k]} * n.choose {k}' for k in range(9))
w(f'''theorem a_closed224186 (n : ℕ) :
    a (n + 1) = {rhs} := by
  rw [a_eq_G224186]
  simp only [G_closed224186 n]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := D_facts224186
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, d0, d1, d2, d3, d4, d5, d6, d7, d8]
  ring
''')
# choose lemmas
w('''theorem ch1_224186 (n : ℕ) : (n.choose 1 : ℚ) = n := by simp
''')
for k in range(2,9):
    prod=' * '.join(['(n : ℚ)']+[f'((n : ℚ) - {i})' for i in range(1,k)])
    w(f'''theorem ch{k}_224186 (n : ℕ) : (n.choose {k} : ℚ) = {prod} / {factorial(k)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1).choose {k} = n.choose {k-1} + n.choose {k} from Nat.choose_succ_succ' n {k-1},
      Nat.cast_add, ih, ch{k-1}_224186]
    push_cast
    ring
''')
Q='(1 : ℚ) + (2173/420 : ℚ) * (n : ℚ) + (56759/5040 : ℚ) * (n : ℚ) ^ 2 + (215/16 : ℚ) * (n : ℚ) ^ 3 + (615/64 : ℚ) * (n : ℚ) ^ 4 + (169/40 : ℚ) * (n : ℚ) ^ 5 + (179/160 : ℚ) * (n : ℚ) ^ 6 + (55/336 : ℚ) * (n : ℚ) ^ 7 + (41/4032 : ℚ) * (n : ℚ) ^ 8'
w(f'''theorem closedQ224186 (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = {Q} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_closed224186]
  push_cast
  rw [ch1_224186, ch2_224186, ch3_224186, ch4_224186, ch5_224186, ch6_224186, ch7_224186,
    ch8_224186]
  simp only [Nat.choose_zero_right, Nat.cast_one]
  ring
''')
open(sys.argv[1],'w').write('\n'.join(out))
