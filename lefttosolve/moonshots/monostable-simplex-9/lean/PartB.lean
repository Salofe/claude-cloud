import Mathlib

namespace OMA.Physics.MonostableSimplexNine

/-- Parent position of position `k` (`1 ≤ k ≤ p.length`). -/
def parentOf (p : List ℕ) (k : ℕ) : ℕ := p.getD (p.length - k) 0

/-- Ancestors-or-self of position `k`, with fuel. -/
def ancAux (p : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | fuel + 1, k => if k = 0 then [0] else k :: ancAux p fuel (parentOf p k)

/-- Ancestors-or-self of the last position. A new position may be attached to any of them. -/
def anc (p : List ℕ) : List ℕ := ancAux p p.length p.length

/-- All preorder patterns with `n + 1` positions. -/
def gen : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (gen n).flatMap (fun p => (anc p).map (fun a => a :: p))

/-- Parent of position `k` after inserting a new first child of position `q`. -/
def ms9B_F (p : List ℕ) (q k : ℕ) : ℕ :=
  if k ≤ q then parentOf p k else if k = q + 1 then q else
    if parentOf p (k - 1) ≤ q then parentOf p (k - 1) else parentOf p (k - 1) + 1

def ms9B_mk (F : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => F (j + 1) :: ms9B_mk F j

def ms9B_ins (p : List ℕ) (q : ℕ) : List ℕ := ms9B_mk (ms9B_F p q) (p.length + 1)

def ms9B_memN (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => decide (a = b) || ms9B_memN a l

def ms9B_isPat : List ℕ → Bool
  | [] => true
  | a :: p => ms9B_isPat p && ms9B_memN a (anc p)

def ms9B_upto (P : ℕ → Bool) : ℕ → Bool
  | 0 => P 0
  | m + 1 => ms9B_upto P m && P (m + 1)

def ms9B_chkL (n : ℕ) (l : List (List ℕ)) : Bool :=
  l.all (fun p =>
    ms9B_upto (fun k => decide (k = 0) || decide (parentOf p k < k)) n &&
    ms9B_upto (fun q =>
      ms9B_isPat (ms9B_ins p q) && decide ((ms9B_ins p q).length = n + 1) &&
      ms9B_upto (fun k => decide (k = 0) ||
        decide (parentOf (ms9B_ins p q) k = ms9B_F p q k)) (n + 1)) n)

theorem ms9B_step {n : ℕ} {l : List (List ℕ)} (a c : ℕ)
    (h1 : ms9B_chkL n ((l.drop a).take c) = true) (h2 : ms9B_chkL n (l.drop (a + c)) = true) :
    ms9B_chkL n (l.drop a) = true := by
  rw [← List.take_append_drop c (l.drop a)]
  unfold ms9B_chkL at *
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rwa [List.drop_drop]

theorem ms9B_c0 : ms9B_chkL 0 (gen 0) = true := by decide +kernel

theorem ms9B_c1 : ms9B_chkL 1 (gen 1) = true := by decide +kernel

theorem ms9B_c2 : ms9B_chkL 2 (gen 2) = true := by decide +kernel

theorem ms9B_c3 : ms9B_chkL 3 (gen 3) = true := by decide +kernel

theorem ms9B_c4 : ms9B_chkL 4 (gen 4) = true := by decide +kernel

theorem ms9B_c5 : ms9B_chkL 5 (gen 5) = true := by decide +kernel

theorem ms9B_c6 : ms9B_chkL 6 (gen 6) = true := by decide +kernel

theorem ms9B_c7_0 : ms9B_chkL 7 (((gen 7).drop 0).take 150) = true := by
  decide +kernel

theorem ms9B_c7_150 : ms9B_chkL 7 (((gen 7).drop 150).take 150) = true := by
  decide +kernel

theorem ms9B_c7_300 : ms9B_chkL 7 (((gen 7).drop 300).take 150) = true := by
  decide +kernel

theorem ms9B_c7_450 : ms9B_chkL 7 ((gen 7).drop 450) = true := by decide +kernel

theorem ms9B_c7_from300 : ms9B_chkL 7 ((gen 7).drop 300) = true :=
  ms9B_step 300 150 ms9B_c7_300 ms9B_c7_450

theorem ms9B_c7_from150 : ms9B_chkL 7 ((gen 7).drop 150) = true :=
  ms9B_step 150 150 ms9B_c7_150 ms9B_c7_from300

theorem ms9B_c7_from0 : ms9B_chkL 7 ((gen 7).drop 0) = true :=
  ms9B_step 0 150 ms9B_c7_0 ms9B_c7_from150

theorem ms9B_c7 : ms9B_chkL 7 (gen 7) = true := by
  have h := ms9B_c7_from0
  rwa [List.drop_zero] at h

theorem ms9B_c8_0 : ms9B_chkL 8 (((gen 8).drop 0).take 200) = true := by
  decide +kernel

theorem ms9B_c8_200 : ms9B_chkL 8 (((gen 8).drop 200).take 200) = true := by
  decide +kernel

theorem ms9B_c8_400 : ms9B_chkL 8 (((gen 8).drop 400).take 200) = true := by
  decide +kernel

theorem ms9B_c8_600 : ms9B_chkL 8 (((gen 8).drop 600).take 200) = true := by
  decide +kernel

theorem ms9B_c8_800 : ms9B_chkL 8 (((gen 8).drop 800).take 200) = true := by
  decide +kernel

theorem ms9B_c8_1000 : ms9B_chkL 8 (((gen 8).drop 1000).take 200) = true := by
  decide +kernel

theorem ms9B_c8_1200 : ms9B_chkL 8 (((gen 8).drop 1200).take 200) = true := by
  decide +kernel

theorem ms9B_c8_1400 : ms9B_chkL 8 (((gen 8).drop 1400).take 200) = true := by
  decide +kernel

theorem ms9B_c8_1600 : ms9B_chkL 8 ((gen 8).drop 1600) = true := by decide +kernel

theorem ms9B_c8_from1400 : ms9B_chkL 8 ((gen 8).drop 1400) = true :=
  ms9B_step 1400 200 ms9B_c8_1400 ms9B_c8_1600

theorem ms9B_c8_from1200 : ms9B_chkL 8 ((gen 8).drop 1200) = true :=
  ms9B_step 1200 200 ms9B_c8_1200 ms9B_c8_from1400

theorem ms9B_c8_from1000 : ms9B_chkL 8 ((gen 8).drop 1000) = true :=
  ms9B_step 1000 200 ms9B_c8_1000 ms9B_c8_from1200

theorem ms9B_c8_from800 : ms9B_chkL 8 ((gen 8).drop 800) = true :=
  ms9B_step 800 200 ms9B_c8_800 ms9B_c8_from1000

theorem ms9B_c8_from600 : ms9B_chkL 8 ((gen 8).drop 600) = true :=
  ms9B_step 600 200 ms9B_c8_600 ms9B_c8_from800

theorem ms9B_c8_from400 : ms9B_chkL 8 ((gen 8).drop 400) = true :=
  ms9B_step 400 200 ms9B_c8_400 ms9B_c8_from600

theorem ms9B_c8_from200 : ms9B_chkL 8 ((gen 8).drop 200) = true :=
  ms9B_step 200 200 ms9B_c8_200 ms9B_c8_from400

theorem ms9B_c8_from0 : ms9B_chkL 8 ((gen 8).drop 0) = true :=
  ms9B_step 0 200 ms9B_c8_0 ms9B_c8_from200

theorem ms9B_c8 : ms9B_chkL 8 (gen 8) = true := by
  have h := ms9B_c8_from0
  rwa [List.drop_zero] at h

theorem ms9B_chk_lev : ∀ n ≤ 8, ms9B_chkL n (gen n) = true := by
  intro n hn
  interval_cases n
  · exact ms9B_c0
  · exact ms9B_c1
  · exact ms9B_c2
  · exact ms9B_c3
  · exact ms9B_c4
  · exact ms9B_c5
  · exact ms9B_c6
  · exact ms9B_c7
  · exact ms9B_c8

theorem ms9B_upto_spec {P : ℕ → Bool} {m : ℕ} (h : ms9B_upto P m = true) :
    ∀ k ≤ m, P k = true := by
  induction m with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simpa [ms9B_upto] using h
  | succ m ih =>
    intro k hk
    simp only [ms9B_upto, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
    · exact ih h.1 k (by omega)
    · have : k = m + 1 := by omega
      subst this
      exact h.2

theorem ms9B_memN_spec {a : ℕ} {l : List ℕ} (h : ms9B_memN a l = true) : a ∈ l := by
  induction l with
  | nil => simp [ms9B_memN] at h
  | cons b l ih =>
    simp only [ms9B_memN, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem ms9B_isPat_spec {p : List ℕ} (h : ms9B_isPat p = true) : p ∈ gen p.length := by
  induction p with
  | nil => simp [gen]
  | cons a p ih =>
    simp only [ms9B_isPat, Bool.and_eq_true] at h
    simp only [List.length_cons, gen, List.mem_flatMap, List.mem_map]
    exact ⟨p, ih h.1, a, ms9B_memN_spec h.2, rfl⟩

theorem ms9B_facts {n : ℕ} (hn : n ≤ 8) {p : List ℕ} (hp : p ∈ gen n) :
    (∀ k, 1 ≤ k → k ≤ n → parentOf p k < k) ∧
    ∀ q ≤ n, ms9B_ins p q ∈ gen (n + 1) ∧
      ∀ k, 1 ≤ k → k ≤ n + 1 → parentOf (ms9B_ins p q) k = ms9B_F p q k := by
  have h1 := ms9B_chk_lev n hn
  simp only [ms9B_chkL, List.all_eq_true] at h1
  have h2 := h1 p hp
  simp only [Bool.and_eq_true] at h2
  obtain ⟨hA, hB⟩ := h2
  refine ⟨fun k hk1 hk2 => ?_, fun q hq => ?_⟩
  · have := ms9B_upto_spec hA k hk2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · exact h
  · have := ms9B_upto_spec hB q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hpat, hlen⟩, hk⟩ := this
    refine ⟨?_, fun k hk1 hk2 => ?_⟩
    · have := ms9B_isPat_spec hpat
      rwa [hlen] at this
    · have := ms9B_upto_spec hk k hk2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · omega
      · exact h

theorem ms9B_build (G : ℕ → ℕ) : ∀ n, n ≤ 9 → (∀ x, 1 ≤ x → x ≤ n → G x < x) →
    ∃ p ∈ gen n, ∃ pos : ℕ → ℕ, (∀ x ≤ n, pos x ≤ n) ∧
      (∀ x y, x ≤ n → y ≤ n → pos x = pos y → x = y) ∧ pos 0 = 0 ∧
      ∀ x, 1 ≤ x → x ≤ n → parentOf p (pos x) = pos (G x) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨[], by simp [gen], fun _ => 0, fun _ _ => le_refl _,
      fun x y hx hy _ => by omega, rfl, fun x h1 h2 => by omega⟩
  | succ n ih =>
    intro hn hG
    obtain ⟨p, hp, pos, hbd, hinj, h0, hpar⟩ :=
      ih (by omega) (fun x h1 h2 => hG x h1 (by omega))
    obtain ⟨hlt, hins⟩ := ms9B_facts (by omega) hp
    have hGn : G (n + 1) ≤ n := by
      have := hG (n + 1) (by omega) le_rfl
      omega
    have hqn : pos (G (n + 1)) ≤ n := hbd _ hGn
    obtain ⟨hmem, hF⟩ := hins (pos (G (n + 1))) hqn
    refine ⟨ms9B_ins p (pos (G (n + 1))), hmem,
      fun y => if y = n + 1 then pos (G (n + 1)) + 1 else
        if pos y ≤ pos (G (n + 1)) then pos y else pos y + 1, ?_, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      by_cases h : x = n + 1
      · rw [if_pos h]; omega
      · have := hbd x (by omega)
        rw [if_neg h]
        split_ifs <;> omega
    · intro x y hx hy hxy
      dsimp only at hxy
      by_cases h1 : x = n + 1 <;> by_cases h2 : y = n + 1
      · omega
      · have := hbd y (by omega)
        rw [if_pos h1, if_neg h2] at hxy
        split_ifs at hxy <;> omega
      · have := hbd x (by omega)
        rw [if_neg h1, if_pos h2] at hxy
        split_ifs at hxy <;> omega
      · rw [if_neg h1, if_neg h2] at hxy
        by_contra hne
        have hpne : pos x ≠ pos y := fun e => hne (hinj x y (by omega) (by omega) e)
        split_ifs at hxy <;> omega
    · dsimp only
      rw [if_neg (by omega), h0, if_pos (Nat.zero_le _)]
    · intro x h1 h2
      dsimp only
      by_cases hx : x = n + 1
      · subst hx
        rw [if_pos rfl, if_neg (by omega), if_pos le_rfl, hF _ (by omega) (by omega)]
        simp only [ms9B_F]
        rw [if_neg (by omega)]
        simp
      · have hxn : x ≤ n := by omega
        have hGx : G x < x := hG x h1 (by omega)
        have hGx' : G x ≠ n + 1 := by omega
        have hx1 : 1 ≤ pos x := by
          by_contra hc
          have : x = 0 := hinj x 0 hxn (Nat.zero_le _) (by omega)
          omega
        have hpx := hpar x h1 hxn
        have hl := hlt (pos x) hx1 (hbd x hxn)
        have hb := hbd x hxn
        rw [if_neg hx, if_neg hGx']
        by_cases hc : pos x ≤ pos (G (n + 1))
        · rw [if_pos hc, hF (pos x) hx1 (by omega)]
          simp only [ms9B_F]
          rw [if_pos hc, hpx, if_pos (by omega)]
        · rw [if_neg hc, hF (pos x + 1) (by omega) (by omega)]
          simp only [ms9B_F, Nat.add_sub_cancel]
          rw [if_neg (by omega), if_neg (by omega), hpx]

theorem exists_preorder (f : Fin 10 → Fin 10) (r : Fin 10) (ν : Fin 10 → ℝ)
    (hf : ∀ i, i ≠ r → ν i < ν (f i)) :
    ∃ (e : Fin 10 ≃ Fin 10) (p : List ℕ), p ∈ gen 9 ∧ e 0 = r ∧
      ∀ m : Fin 10, m ≠ 0 → ((e.symm (f (e m)) : Fin 10) : ℕ) = parentOf p m := by
  classical
  set σ := Tuple.sort (fun i => -ν i) with hσ
  have hmono : Monotone ((fun i => -ν i) ∘ σ) := Tuple.monotone_sort _
  have key : ∀ x : Fin 10, σ x ≠ r → σ.symm (f (σ x)) < x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h1 := hmono hcon
    simp only [Function.comp, Equiv.apply_symm_apply] at h1
    have := hf (σ x) hx
    linarith
  have h0 : σ 0 = r := by
    by_contra h
    have := key 0 h
    rw [Fin.lt_def] at this
    simp at this
  let G : ℕ → ℕ := fun x => if h : x < 10 then ((σ.symm (f (σ ⟨x, h⟩)) : Fin 10) : ℕ) else 0
  have hG : ∀ x, 1 ≤ x → x ≤ 9 → G x < x := by
    intro x h1 h2
    have hx : x < 10 := by omega
    have hne : σ ⟨x, hx⟩ ≠ r := by
      rw [← h0]
      intro h
      have := σ.injective h
      rw [Fin.ext_iff] at this
      simp at this
      omega
    have := key ⟨x, hx⟩ hne
    rw [Fin.lt_def] at this
    simp only [G, dif_pos hx]
    exact this
  obtain ⟨p, hp, pos, hbd, hinj, hpos0, hpar⟩ := ms9B_build G 9 le_rfl hG
  let τf : Fin 10 → Fin 10 := fun x => ⟨pos x, by have := hbd x (by omega); omega⟩
  have hτinj : Function.Injective τf := by
    intro x y h
    simp only [τf, Fin.mk.injEq] at h
    exact Fin.ext (hinj x y (by omega) (by omega) h)
  let τ : Fin 10 ≃ Fin 10 := Equiv.ofBijective τf hτinj.bijective_of_finite
  have hτ : ∀ x, ((τ x : Fin 10) : ℕ) = pos x := fun x => rfl
  have hτ0 : τ 0 = 0 := Fin.ext (by rw [hτ]; simpa using hpos0)
  refine ⟨τ.symm.trans σ, p, hp, ?_, ?_⟩
  · rw [Equiv.trans_apply, ← h0]
    congr 1
    rw [Equiv.symm_apply_eq, hτ0]
  · intro m hm
    have hxm : τ (τ.symm m) = m := τ.apply_symm_apply m
    have hx0 : ((τ.symm m : Fin 10) : ℕ) ≠ 0 := by
      intro h
      have : τ.symm m = 0 := Fin.ext h
      rw [this, hτ0] at hxm
      exact hm hxm.symm
    have hval : ((m : Fin 10) : ℕ) = pos (τ.symm m) := by rw [← hxm, hτ]; simp
    have := hpar (τ.symm m) (by omega) (by omega)
    simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm]
    rw [hval, this, hτ]
    congr 1
    simp only [G, dif_pos (τ.symm m).isLt]

end OMA.Physics.MonostableSimplexNine
