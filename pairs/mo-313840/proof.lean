import OMAStatements.S_mo_313840

open OMA.S_mo_313840 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313840.main) := by
  intro H
  obtain ⟨T, hT, u, P, V, hpde, hinit, hbd, _⟩ :=
    H (fun _ => (1 : ℝ)) (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => (1 : ℝ))) 1 1 0 one_pos one_pos
  have h1X : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hT.le⟩
  have hp := (hpde 1 h1X 0 h0I).2.2.2.2.1
  have hut : derivWithin (u 1) (Set.Icc (0 : ℝ) T) 0 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun t ht => (hbd t ht).2.2.1)
      (hbd 0 h0I).2.2.1]
    exact congrFun (derivWithin_const _ _) _
  have hPx : derivWithin (fun y => P y 0) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun y hy => (hinit y hy).2)
      (hinit 1 h1X).2]
    exact congrFun (derivWithin_const _ _) _
  simp only at hp
  rw [hut, hPx] at hp
  norm_num at hp
