import OMAStatements.S_mo_487411

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  let i : E →* T :=
    { toFun := fun e => e • (1 : T)
      map_one' := one_smul E (1 : T)
      map_mul' := fun e f => by
        rw [h e f 1 1, mul_one] }
  refine ⟨i, fun e => rfl, ?_⟩
  rintro _ ⟨e, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  show g * (e • (1 : T)) = (e • (1 : T)) * g
  have h1 : g * (e • (1 : T)) = e • g := by
    conv_lhs => rw [← one_smul E g]
    rw [h 1 e g 1, one_mul, mul_one]
  have h2 : (e • (1 : T)) * g = e • g := by
    conv_lhs => rw [← one_smul E g]
    rw [h e 1 1 g, mul_one, one_mul]
  rw [h1, h2]
