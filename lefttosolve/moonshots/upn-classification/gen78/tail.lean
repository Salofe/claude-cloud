theorem upw1052_part_pt (n p : ℕ) (hp : p ∈ n.primeFactors) :
    upw1052_pt (p ^ n.factorization p) := by
  intro h2
  have hpp := (Nat.mem_primeFactors.1 hp).1
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h2)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h2p).symm
  exact ⟨n.factorization p, by rw [hp2]⟩

theorem upw1052_parts (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (k : ℕ)
    (hc : n.primeFactors.card = k) :
    ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 2 ≤ f i) ∧ (∀ i j, i ≠ j → Nat.Coprime (f i) (f j)) ∧
      (∀ i, upw1052_pt (f i)) ∧ ∏ i, (1 + f i) = 2 * ∏ i, f i := by
  have hf := upw1052_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upw1052_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upw1052_part_ge n q hq
    omega
  have hS : (n.primeFactors.image (fun p => p ^ n.factorization p)).card = k := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have hge : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_ge n p hp
  have hpt : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), upw1052_pt x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_pt n p hp
  have hcop : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      ∀ y ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upw1052_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  have h1 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), (1 + x) = 2 * n := by
    rw [Finset.prod_image hinj]; exact hf
  have h2 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
    rw [Finset.prod_image hinj]; exact hnp
  set S := n.primeFactors.image (fun p => p ^ n.factorization p) with hSdef
  have hprod : ∀ F : ℕ → ℕ, ∏ x ∈ S, F x = ∏ i : Fin k, F (S.orderEmbOfFin hS i) := by
    intro F
    calc ∏ x ∈ S, F x = ∏ x ∈ Finset.univ.image (S.orderEmbOfFin hS), F x := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∏ i : Fin k, F (S.orderEmbOfFin hS i) :=
          Finset.prod_image (fun i _ j _ hij => (S.orderEmbOfFin hS).injective hij)
  rw [hprod] at h1 h2
  have hm : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  refine ⟨fun i => S.orderEmbOfFin hS i, (S.orderEmbOfFin hS).strictMono,
    fun i => hge _ (hm i), fun i j hij => hcop _ (hm i) _ (hm j) ?_, fun i => hpt _ (hm i), ?_⟩
  · exact fun h => hij ((S.orderEmbOfFin hS).injective h)
  · rw [h1, h2]
