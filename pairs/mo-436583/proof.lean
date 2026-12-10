import OMAStatements.S_mo_436583

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_436583.main := by
  intro p _ G _ _
  rintro ⟨S, F, hF⟩
  let X : OMA.S_mo_436583.Rep p G := ⟨1⟩
  let u : OMA.S_mo_436583.SL₂ p := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let f : X ⟶ X := ⟨u, fun g => by simp [X]⟩
  let e : X ⟶ X := ⟨1, fun g => by simp⟩
  have hfe : F.map f = F.map e := Subsingleton.elim _ _
  have h := F.map_injective hfe
  have h2 := congrArg (fun m : X ⟶ X => ((m.val : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1)) h
  simp [f, e, u] at h2
