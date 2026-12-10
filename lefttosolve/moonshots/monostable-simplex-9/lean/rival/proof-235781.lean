import Mathlib

/-!
Shared interface for the Lean proof that no monostable simplex exists in dimension nine.
Statement definitions (`centroid`, `StableFacet`) are copied verbatim from statement.lean.
Three parts (A geometry, B relabelling, C certificates); here part A is the finished PartA.lean.
-/

namespace OMA.Physics.MonostableSimplexNine

noncomputable def centroid (v : Fin 10 → Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun c => (∑ l, v l c) / 10

def StableFacet (v : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ∑ c, (centroid v c - ∑ l, w l * v l c) * (v j c - v k c) = 0

/-- Inner product on `Fin 9 → ℝ`, written out. -/
def dot (x y : Fin 9 → ℝ) : ℝ := ∑ c, x c * y c

/-! ### Preorder patterns (shared by parts B and C)

A rooted tree on positions `0..n` listed in depth-first preorder is stored as a list of length `n`, newest
position first: `parentOf p k` is the parent position of position `k` (for `1 ≤ k ≤ n`). -/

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

theorem gen_nine_length : (gen 9).length = 4862 := by decide +kernel

/-! ### Part A (geometry), copied from PartA.lean -/
theorem ms9A_dot_comm (x y : Fin 9 → ℝ) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

theorem ms9A_sum_dot (g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0) (y : Fin 9 → ℝ) :
    ∑ l, dot (g l) y = 0 := by
  unfold dot
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  rw [← Finset.sum_mul, hsum c, zero_mul]

theorem ms9A_stable (v g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0)
    (hrep : ∀ y : Fin 9 → ℝ, ∀ c', ∑ l, (∑ c, g l c * y c) * v l c' = y c')
    (hval : ∀ i j k, j ≠ i → k ≠ i → ∑ c, g i c * (v j c - v k c) = 0)
    (i : Fin 10) (h : ∀ j, j ≠ i → dot (g i) (g j) < dot (g i) (g i)) : StableFacet v i := by
  set D := dot (g i) (g i) with hD
  have hS := ms9A_sum_dot g hsum (g i)
  have hle : ∀ l, dot (g l) (g i) ≤ D := by
    intro l
    by_cases hl : l = i
    · subst hl; exact le_rfl
    · rw [ms9A_dot_comm]; exact (h l hl).le
  have hDpos : 0 < D := by
    have hlt : ∑ l, dot (g l) (g i) < ∑ _l : Fin 10, D := by
      apply Finset.sum_lt_sum (fun l _ => hle l)
      refine ⟨if i = 0 then 1 else 0, Finset.mem_univ _, ?_⟩
      have hne : (if i = 0 then (1 : Fin 10) else 0) ≠ i := by
        split_ifs with h0
        · rw [h0]; decide
        · exact Ne.symm h0
      rw [ms9A_dot_comm]; exact h _ hne
    rw [hS] at hlt
    simp at hlt
    linarith
  have hD0 : D ≠ 0 := hDpos.ne'
  refine ⟨fun l => (1 - dot (g l) (g i) / D) / 10, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [← hD, div_self hD0]; ring
  · intro j hj
    simp only
    have : dot (g j) (g i) / D < 1 := by
      rw [div_lt_one hDpos, ms9A_dot_comm]; exact h j hj
    linarith
  · simp only
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hS]
    simp
  · intro j k hj hk
    have hpt : ∀ c, centroid v c - ∑ l, (1 - dot (g l) (g i) / D) / 10 * v l c
        = (1 / (10 * D)) * g i c := by
      intro c
      have hr := hrep (g i) c
      unfold centroid
      have e1 : ∑ l, (1 - dot (g l) (g i) / D) / 10 * v l c
          = (∑ l, v l c) / 10 - (∑ l, dot (g l) (g i) * v l c) / (10 * D) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        field_simp
      rw [e1]
      unfold dot
      rw [hr]
      ring
    simp_rw [hpt, mul_assoc, ← Finset.mul_sum, hval i j k hj hk, mul_zero]

theorem exists_gradients (v : Fin 10 → Fin 9 → ℝ) (hv : AffineIndependent ℝ v) :
    ∃ g : Fin 10 → Fin 9 → ℝ, (∀ c, ∑ i, g i c = 0) ∧ (∀ i j, i ≠ j → g i ≠ g j) ∧
      ∀ i, ¬ StableFacet v i → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j) := by
  have htot : affineSpan ℝ (Set.range v) = ⊤ := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let b : AffineBasis (Fin 10) ℝ (Fin 9 → ℝ) := ⟨v, hv, htot⟩
  have hb : ∀ j, b j = v j := fun j => rfl
  let g : Fin 10 → Fin 9 → ℝ := fun i c => (b.coord i).linear (fun j => if c = j then 1 else 0)
  have hlin : ∀ i (x : Fin 9 → ℝ), (b.coord i).linear x = ∑ c, g i c * x c := by
    intro i x
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hlin0 : ∀ i (x : Fin 9 → ℝ), (b.coord i).linear x = b.coord i x - b.coord i 0 := by
    intro i x
    have h1 := (b.coord i).linearMap_vsub x 0
    simpa using h1
  have hdiff : ∀ i j k, ∑ c, g i c * (v j c - v k c) = b.coord i (v j) - b.coord i (v k) := by
    intro i j k
    have h1 := (b.coord i).linearMap_vsub (v j) (v k)
    rw [vsub_eq_sub, vsub_eq_sub, hlin] at h1
    simpa using h1
  have hco : ∀ i j, b.coord i (v j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hb j, b.coord_apply]
  have hsum : ∀ c, ∑ i, g i c = 0 := by
    intro c
    have : ∀ i, g i c = b.coord i (fun j => if c = j then 1 else 0) - b.coord i 0 :=
      fun i => hlin0 i _
    simp_rw [this]
    rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have hrep : ∀ y : Fin 9 → ℝ, ∀ c', ∑ l, (∑ c, g l c * y c) * v l c' = y c' := by
    intro y c'
    have e : ∀ l, ∑ c, g l c * y c = b.coord l y - b.coord l 0 := by
      intro l
      rw [← hlin, hlin0]
    simp_rw [e, sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 := congrFun (b.linear_combination_coord_eq_self y) c'
    have h2 := congrFun (b.linear_combination_coord_eq_self 0) c'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] at h1 h2
    rw [h1, h2]
    simp
  have hval : ∀ i j k, j ≠ i → k ≠ i → ∑ c, g i c * (v j c - v k c) = 0 := by
    intro i j k hj hk
    rw [hdiff, hco, hco, if_neg (Ne.symm hj), if_neg (Ne.symm hk), sub_self]
  refine ⟨g, hsum, ?_, ?_⟩
  · intro i j hij hg
    have h1 := hdiff i i j
    have h2 := hdiff j i j
    rw [hco, hco, if_pos rfl, if_neg hij] at h1
    rw [hco, hco, if_neg (Ne.symm hij), if_pos rfl] at h2
    rw [hg] at h1
    rw [h1] at h2
    norm_num at h2
  · intro i hns
    by_contra hc
    push Not at hc
    exact hns (ms9A_stable v g hsum hrep hval i hc)

-- MS9-PART-B-BEGIN (replace from here to MS9-PART-B-END by the ms9B_ helpers and the proof of exists_preorder from the final PartB.lean, without its shared definitions)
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
-- MS9-PART-B-END

-- MS9-PART-C-BEGIN (replace from here to MS9-PART-C-END by the ms9C_ helpers and the proof of pattern_impossible from the final PartC.lean, without its shared definitions)
/-! ### Generic quadratic forms on lists -/

/-- `∑ i, u_i t_i` (truncated at the shorter list). -/
noncomputable def ms9C_dotL : List ℤ → List ℝ → ℝ
  | a :: u, x :: s => (a : ℝ) * x + ms9C_dotL u s
  | _, _ => 0

/-- `a • u - c • r`, padding the shorter list with zeros. -/
def ms9C_zw (a c : ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (a * x - c * y) :: ms9C_zw a c xs ys
  | [], ys => ys.map (fun y => (-c) * y)
  | xs, [] => xs.map (fun x => a * x)

theorem ms9C_dotL_map (a : ℤ) : ∀ (u : List ℤ) (t : List ℝ),
    ms9C_dotL (u.map (fun x => a * x)) t = a * ms9C_dotL u t
  | [], t => by simp [ms9C_dotL]
  | x :: u, [] => by simp [ms9C_dotL]
  | x :: u, z :: t => by
    simp only [List.map_cons, ms9C_dotL, ms9C_dotL_map a u t]
    push_cast; ring

theorem ms9C_dotL_zw (a c : ℤ) : ∀ (u r : List ℤ) (t : List ℝ),
    ms9C_dotL (ms9C_zw a c u r) t = a * ms9C_dotL u t - c * ms9C_dotL r t
  | [], r, t => by
    rw [show ms9C_zw a c [] r = r.map (fun y => (-c) * y) by cases r <;> rfl, ms9C_dotL_map]
    simp [ms9C_dotL]
  | x :: u, [], t => by
    rw [show ms9C_zw a c (x :: u) [] = (x :: u).map (fun y => a * y) by rfl, ms9C_dotL_map]
    simp [ms9C_dotL]
  | x :: u, y :: r, [] => by simp [ms9C_zw, ms9C_dotL]
  | x :: u, y :: r, z :: t => by
    simp only [ms9C_zw, ms9C_dotL, ms9C_dotL_zw a c u r t]
    push_cast; ring

/-- The quadratic form of an upper triangular integer matrix (list of rows, row `i` starting at the
diagonal entry): `∑ i, U_ii t_i² + 2 ∑ i < j, U_ij t_i t_j`, written row by row. -/
noncomputable def ms9C_F : List (List ℤ) → List ℝ → ℝ
  | row :: U, t0 :: t => t0 * (ms9C_dotL row (t0 :: t) + ms9C_dotL row (0 :: t)) + ms9C_F U t
  | _, _ => 0

theorem ms9C_F_nil_right (U : List (List ℤ)) : ms9C_F U [] = 0 := by
  cases U <;> rfl

theorem ms9C_F_headD (U : List (List ℤ)) (t0 : ℝ) (t : List ℝ) :
    ms9C_F U (t0 :: t) = t0 * (ms9C_dotL (U.headD []) (t0 :: t) + ms9C_dotL (U.headD []) (0 :: t))
      + ms9C_F U.tail t := by
  cases U with
  | nil => simp [ms9C_F, ms9C_dotL]
  | cons row U => simp [ms9C_F]

/-- One step of fraction-free elimination with pivot `a` and the rest `r` of the pivot row. -/
def ms9C_elim (a : ℤ) : List ℤ → List (List ℤ) → List (List ℤ)
  | [], U => U.map (fun row => row.map (fun x => a * x))
  | ri :: r, U => ms9C_zw a ri (U.headD []) (ri :: r) :: ms9C_elim a r U.tail

theorem ms9C_F_scale (a : ℤ) : ∀ (U : List (List ℤ)) (t : List ℝ),
    ms9C_F (U.map (fun row => row.map (fun x => a * x))) t = a * ms9C_F U t
  | [], t => by simp [ms9C_F]
  | row :: U, [] => by simp [ms9C_F]
  | row :: U, t0 :: t => by
    simp only [List.map_cons, ms9C_F, ms9C_dotL_map, ms9C_F_scale a U t]
    ring

theorem ms9C_F_elim (a : ℤ) : ∀ (r : List ℤ) (U : List (List ℤ)) (t : List ℝ),
    ms9C_F (ms9C_elim a r U) t = a * ms9C_F U t - (ms9C_dotL r t) ^ 2
  | [], U, t => by
    rw [ms9C_elim, ms9C_F_scale]
    cases t <;> simp [ms9C_dotL]
  | ri :: r, U, [] => by simp [ms9C_elim, ms9C_F_nil_right, ms9C_dotL]
  | ri :: r, U, t0 :: t => by
    rw [ms9C_elim, ms9C_F, ms9C_dotL_zw, ms9C_dotL_zw, ms9C_F_elim a r U.tail t, ms9C_F_headD U t0 t]
    simp only [ms9C_dotL]
    ring

theorem ms9C_length_elim (a : ℤ) : ∀ (r : List ℤ) (U : List (List ℤ)),
    U.length ≤ (ms9C_elim a r U).length
  | [], U => by simp [ms9C_elim]
  | ri :: r, U => by
    have := ms9C_length_elim a r U.tail
    simp only [ms9C_elim, List.length_cons, List.length_tail] at this ⊢
    omega

/-- Positive definiteness checker (fraction-free Gaussian elimination, fuel `n`). -/
def ms9C_pd : ℕ → List (List ℤ) → Bool
  | 0, U => U.isEmpty
  | _ + 1, [] => true
  | _ + 1, [] :: _ => false
  | n + 1, (a :: r) :: U => decide (0 < a) && ms9C_pd n (ms9C_elim a r U)

theorem ms9C_dotL_zero : ∀ (r : List ℤ) (t : List ℝ), (∀ x ∈ t, x = 0) → ms9C_dotL r t = 0
  | [], t, _ => by simp [ms9C_dotL]
  | a :: r, [], _ => by simp [ms9C_dotL]
  | a :: r, z :: t, h => by
    simp only [ms9C_dotL]
    rw [h z (by simp), ms9C_dotL_zero r t (fun x hx => h x (by simp [hx]))]
    ring

theorem ms9C_pd_sound : ∀ (n : ℕ) (U : List (List ℤ)), ms9C_pd n U = true →
    ∀ t : List ℝ, t.length ≤ U.length → 0 ≤ ms9C_F U t ∧ (ms9C_F U t = 0 → ∀ x ∈ t, x = 0)
  | n, U, _, [], _ => by simp [ms9C_F_nil_right]
  | 0, U, h, t0 :: t, ht => by
    simp only [ms9C_pd, List.isEmpty_iff] at h
    subst h
    simp at ht
  | n + 1, [], _, t0 :: t, ht => by simp at ht
  | n + 1, [] :: U, h, t0 :: t, _ => by simp [ms9C_pd] at h
  | n + 1, (a :: r) :: U, h, t0 :: t, ht => by
    simp only [ms9C_pd, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hrest⟩ := h
    have hlen : t.length ≤ (ms9C_elim a r U).length := by
      have := ms9C_length_elim a r U
      simp at ht
      omega
    obtain ⟨h0, h1⟩ := ms9C_pd_sound n _ hrest t hlen
    have key : (a : ℝ) * ms9C_F ((a :: r) :: U) (t0 :: t)
        = ((a : ℝ) * t0 + ms9C_dotL r t) ^ 2 + ms9C_F (ms9C_elim a r U) t := by
      rw [ms9C_F_elim]
      simp only [ms9C_F, ms9C_dotL]
      ring
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hnn : 0 ≤ ms9C_F ((a :: r) :: U) (t0 :: t) := by
      have : 0 ≤ (a : ℝ) * ms9C_F ((a :: r) :: U) (t0 :: t) := by
        rw [key]; positivity
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    refine ⟨hnn, fun hz => ?_⟩
    rw [hz, mul_zero] at key
    have hsq : ((a : ℝ) * t0 + ms9C_dotL r t) ^ 2 = 0 := by nlinarith [sq_nonneg ((a : ℝ) * t0 + ms9C_dotL r t)]
    have hF : ms9C_F (ms9C_elim a r U) t = 0 := by nlinarith [sq_nonneg ((a : ℝ) * t0 + ms9C_dotL r t)]
    have ht0 := h1 hF
    have hd := ms9C_dotL_zero r t ht0
    rw [hd, add_zero] at hsq
    have : (a : ℝ) * t0 = 0 := by simpa using hsq
    have ht00 : t0 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt ha')
      · exact h
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h, ht00]
    · exact ht0 x h

/-- The matrix of `2 (u·t) (v·t)`. -/
def ms9C_prodU : List ℤ → List ℤ → List (List ℤ)
  | ui :: u, vi :: v => (2 * ui * vi :: ms9C_zw ui (-vi) v u) :: ms9C_prodU u v
  | _, _ => []

theorem ms9C_F_prodU : ∀ (u v : List ℤ) (t : List ℝ),
    ms9C_F (ms9C_prodU u v) t = 2 * ms9C_dotL u t * ms9C_dotL v t
  | [], v, t => by simp [ms9C_prodU, ms9C_F, ms9C_dotL]
  | ui :: u, [], t => by
    rw [show ms9C_prodU (ui :: u) [] = [] by rfl]
    cases t <;> simp [ms9C_F, ms9C_dotL]
  | ui :: u, vi :: v, [] => by simp [ms9C_prodU, ms9C_F, ms9C_dotL]
  | ui :: u, vi :: v, t0 :: t => by
    rw [ms9C_prodU, ms9C_F, ms9C_F_prodU u v t]
    simp only [ms9C_dotL, ms9C_dotL_zw]
    push_cast; ring

/-- Sum of two upper triangular matrices (padding with zeros). -/
def ms9C_addU : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | r :: U, q :: V => ms9C_zw 1 (-1) r q :: ms9C_addU U V
  | [], V => V
  | U, [] => U

theorem ms9C_F_addU : ∀ (U V : List (List ℤ)) (t : List ℝ),
    ms9C_F (ms9C_addU U V) t = ms9C_F U t + ms9C_F V t
  | [], V, t => by
    rw [show ms9C_addU [] V = V by cases V <;> rfl]
    cases t <;> simp [ms9C_F]
  | r :: U, [], t => by
    rw [show ms9C_addU (r :: U) [] = r :: U by rfl]
    cases t <;> simp [ms9C_F]
  | r :: U, q :: V, [] => by simp [ms9C_addU, ms9C_F]
  | r :: U, q :: V, t0 :: t => by
    simp only [ms9C_addU, ms9C_F, ms9C_dotL_zw, ms9C_F_addU U V t]
    push_cast; ring

theorem ms9C_F_foldr (t : List ℝ) : ∀ L : List (List (List ℤ)),
    ms9C_F (L.foldr ms9C_addU []) t = (L.map (fun U => ms9C_F U t)).sum
  | [] => by cases t <;> simp [ms9C_F]
  | U :: L => by simp [ms9C_F_addU, ms9C_F_foldr t L]

/-! ### The matrix of a pattern -/

/-- The list `c e_k`. -/
def ms9C_unitL (k : ℕ) (c : ℤ) : List ℤ := List.replicate k 0 ++ [c]

theorem ms9C_dotL_unitL (c : ℤ) : ∀ (k : ℕ) (s : List ℝ), ms9C_dotL (ms9C_unitL k c) s = c * s.getD k 0
  | 0, [] => by simp [ms9C_unitL, ms9C_dotL]
  | 0, z :: s => by simp [ms9C_unitL, ms9C_dotL]
  | k + 1, [] => by simp [ms9C_unitL, ms9C_dotL]
  | k + 1, z :: s => by
    have := ms9C_dotL_unitL c k s
    simp only [ms9C_unitL] at this ⊢
    simp [List.replicate_succ, ms9C_dotL, this]

theorem ms9C_dotL_ones : ∀ (n : ℕ) (s : List ℝ), ms9C_dotL (List.replicate n 1) s = (s.take n).sum
  | 0, s => by cases s <;> simp [ms9C_dotL]
  | n + 1, [] => by simp [ms9C_dotL]
  | n + 1, z :: s => by simp [List.replicate_succ, ms9C_dotL, ms9C_dotL_ones n s]

/-- The linear form `t_m - t_j` in the variables `t_1, …, t_9`, where `t_0 = -(t_1 + … + t_9)`. -/
def ms9C_vecV (m j : ℕ) : List ℤ :=
  ms9C_zw 1 (-1) (ms9C_unitL (m - 1) 1) (if j = 0 then List.replicate 9 1 else ms9C_unitL (j - 1) (-1))

/-- The matrix of `2 ∑ m, y_m t_m (t_m - t_(parentOf p m))`. -/
def ms9C_patU (p y : List ℕ) : List (List ℤ) :=
  ((List.range 9).map (fun i => ms9C_prodU (ms9C_unitL i (y.getD i 0 : ℤ))
    (ms9C_vecV (i + 1) (parentOf p (i + 1))))).foldr ms9C_addU []

/-- The value of `t_j` from `s = [t_1, …, t_9]`. -/
noncomputable def ms9C_T (j : ℕ) (s : List ℝ) : ℝ := if j = 0 then -(s.take 9).sum else s.getD (j - 1) 0

theorem ms9C_F_patU (p y : List ℕ) (s : List ℝ) :
    ms9C_F (ms9C_patU p y) s = ((List.range 9).map (fun i =>
      2 * ((y.getD i 0 : ℝ) * s.getD i 0) * (s.getD i 0 - ms9C_T (parentOf p (i + 1)) s))).sum := by
  rw [ms9C_patU, ms9C_F_foldr, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, ms9C_F_prodU, ms9C_dotL_unitL, ms9C_vecV, ms9C_dotL_zw, ms9C_T,
    Nat.add_sub_cancel]
  split_ifs with hj
  · rw [ms9C_dotL_ones]; push_cast; ring
  · rw [ms9C_dotL_unitL]; push_cast; ring

/-! ### The kernel check -/

/-- The certificate check for one pattern. -/
def ms9C_check (p y : List ℕ) : Bool := ms9C_pd 9 (ms9C_patU p y) && Nat.ble 9 (ms9C_patU p y).length

/-- Nine base-128 digits. -/
def ms9C_unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, w => w % 128 :: ms9C_unpack n (w / 128)

/-- Every pattern passes the check with its packed weights. -/
def ms9C_allOK : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, w :: ws => ms9C_check p (ms9C_unpack 9 w) && ms9C_allOK ps ws

theorem ms9C_allOK_mem : ∀ (G : List (List ℕ)) (W : List ℕ), ms9C_allOK G W = true →
    ∀ p ∈ G, ∃ y, ms9C_check p y = true
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], h, _, _ => by simp [ms9C_allOK] at h
  | q :: G, w :: W, h, p, hp => by
    simp only [ms9C_allOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ms9C_allOK_mem G W h.2 p hp

theorem ms9C_allOK_split : ∀ (W1 W2 : List ℕ) (G : List (List ℕ)) (n : ℕ),
    ms9C_allOK (G.take n) W1 = true → W1.length = n → ms9C_allOK (G.drop n) W2 = true →
    ms9C_allOK G (W1 ++ W2) = true
  | [], W2, G, n, _, hn, h2 => by
    subst hn; simpa using h2
  | w :: W1, W2, [], n, _, _, _ => by simp [ms9C_allOK]
  | w :: W1, W2, p :: G, n, h1, hn, h2 => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.take_succ_cons, ms9C_allOK, Bool.and_eq_true, List.drop_succ_cons] at h1 h2
    simp only [List.cons_append, ms9C_allOK, Bool.and_eq_true]
    exact ⟨h1.1, ms9C_allOK_split W1 W2 G n h1.2 (by simpa using hn) h2⟩

/-- `gen 9` with the first `150 k` patterns dropped. -/
def ms9C_G : ℕ → List (List ℕ)
  | 0 => gen 9
  | k + 1 => (ms9C_G k).drop 150

/-- Packed weights, chunk 0. -/
def ms9C_W0 : List ℕ := [146393619121701377, 145267753576694401, 145258957752107649, 145258889032647297, 145258888497873537, 290522209664173442, 145258923123950337, 655952399060341383, 74912412134049283, 146376061565928065, 145250161659101825, 145250127301460609, 363125195837588866, 1016750611631149447, 944693017865769863, 656462641718301447, 74894854578292227, 146375924129088129, 1016750133834846343, 1089370709239484807, 1017313150079357575, 945255556045542535, 219009836497847939, 297309025279611658, 1096689055144300935, 1089375138432946823, 1089938122995749767, 363125057861797635, 219009869785958147, 297872006380000394, 1168751116445373319, 363125057851377411, 363125057853442051, 291630413768951683, 75462064331933444, 437434451704989699, 363125057853393027, 145813007996470402, 73759846364775426, 436308551798179715, 72625011571097985, 73196896411370498, 796654565340435725, 363178703163774733, 146393447593558657, 145271945735324289, 1016806861762891911, 1088868885260620167, 1016815689787265671, 944758095753450631, 219027291244938883, 297374480581202698, 1024068036552724615, 1089374664367493511, 1089374661423141383, 1089374661939123079, 363124887403185923, 219009699329443587, 297875893323305994, 1097255957012943367, 1161999634607969159, 363124886063154947, 363124886065219459, 291067292027307907, 75461892543727364, 437997229857703683, 363124886323234691, 363687836278720515, 291630242240808963, 73759743554028546, 437434280176846851, 363124886325250307, 145817337323504770, 73759743556109314, 217874931361432578, 72624977211376129, 73196793602688002, 797221364666750605, 145267687298549765, 1024749758195913095, 1089497799209259527, 1162061203232592775, 363146874953533187, 363146874955597699, 291089280917686147, 75483881434105604, 1169880929929335687, 363124884731463427, 363692232991475587, 363692232993540099, 291634638955628547, 73759742755013634, 438001626832603011, 435749861380769795, 363692267344906371, 145817336518231170, 73759742750835714, 438001626836715779, 217874930826659074, 145817336520312066, 73759742750803074, 218437880511661058, 72624976942940673, 73196792799495298, 289950256393996293, 145272118366832773, 365979216887809795, 435789409429129091, 435771851602839555, 363714257566976131, 145830530653570178, 73772936884077570, 438564611137390595, 435749861372414083, 217874930820400258, 145817336782488706, 73759742746657922, 219000830727210114, 217874930820384130, 72624976940843521, 73759742746625282, 218437880505369730, 72624976940843521, 73196792793220226, 289950256654076037, 72633843110331523, 438595363105163523, 217892523006379138, 217883726913357186, 72629374987338241, 73768538839614722, 219000830727177602, 217874930822448642, 217874930820351490, 147519520123472517, 73187926894248449, 72624976940827265, 146960933856840325, 289945858609613189, 72633843110298883, 73192324940759425, 72629374987338113, 72629374987338241, 148658579810125957, 73187926894248449, 72624976940827265, 73759743017157891, 145250023414875267, 72633843110315267, 1238543441396209552]

/-- Packed weights, chunk 1. -/
def ms9C_W1 : List ℕ := [363120556461361286, 73755379330385027, 217303219406308483, 72625081379128579, 146393651606602369, 363164878114178434, 1088870214821433735, 1089437150512943751, 1089441583168836487, 363147217208690435, 219032029132850947, 297379932513768586, 1024636745526759815, 1089376093257863687, 1162000623255753607, 363125226976184067, 363125226978248579, 291067632940337027, 75462233456756484, 1169881407207576455, 363125055187977987, 363688039761217411, 363688039763281923, 291630445725370371, 73759845028922370, 437997433602344835, 435750031837284355, 363692437801420931, 145817404700836994, 73759845024744450, 437997433606457603, 217875033100567810, 145817404702917890, 73759845024711810, 218437948694266882, 72625011034243585, 73196895073404034, 289950460941813765, 145272322914650245, 1097374696752550535, 1162127170172162951, 363146873621841667, 363151306288170883, 363151306290235395, 291093712252323843, 73772936089240578, 365939633156392707, 435749860057433859, 435749860051175427, 363692266013214851, 145817335987651714, 73759741951820802, 438564609807796227, 435749860040722563, 217874930021385346, 145817335983473794, 73759741947643010, 219000829928195202, 217874930021369090, 72624976676602369, 73759741947610370, 218437879974790274, 72624976674505217, 73196791994205314, 289950254787610757, 72633842042881155, 366546598175868803, 435793840495314947, 435771850262792323, 217888124154627202, 145830530116715650, 73772936080884866, 438564609797343363, 217874930015143042, 217874930017207554, 145817335979296002, 73759741941367938, 219000829924017410, 217874930017191298, 145817335979263362, 73759741943432450, 290495474008540418, 72624976672408193, 146960966608161285, 289950254777157893, 72638274711291139, 219581372061336706, 217896920249697538, 217888124156675458, 72629374721000065, 148108856745347717, 219563779877406082, 217874930017158786, 72624976674488961, 148086866514922373, 73187926627910145, 72624976672391809, 73764174618101123, 145254420658193667, 72638274713355651, 73192324672323969, 217892522203202690, 72629374718902785, 74331487989859459, 73187926625812993, 72624976672391809, 73759776571606275, 145254420658193539, 72633876666860803, 437429983064197254, 363124987261225222, 73755378527175939, 217303218603099395, 72625080573838723, 1097943316232754055, 363169310761682691, 435209346973337475, 435772159489918979, 363714599811696771, 145826303864685698, 73773107873268738, 366507462423381891, 435750375415793667, 435750203617134723, 217875101809591426, 145817507771679874, 73759948093490306, 438564781585549443, 217875033090163842, 217875033090131202, 145817439052219650, 73759845014291586, 219000932996941058, 217875033090114946, 145817439052187010, 73759879376094466, 218437983043536130, 72625011030049409, 146961172751911429, 289950495282743557, 72638377784214787, 438604192205424643, 435793840484862083, 217888124150482050, 217888124150449410, 145830530112537858, 73772936074609794, 219563779871212674, 217874930010965250, 217874930010932610]

/-- Packed weights, chunk 2. -/
def ms9C_W2 : List ℕ := [145817335973021058, 148086866500389381, 219563779871163778, 217874930010899970, 217874930010916354, 148086866502437637, 73187926623748609, 72624976670327425, 73764174611858819, 145258818696348931, 72638274705016195, 219581372057158914, 217896920243406210, 217888124150400514, 217888124150400514, 148671806688316165, 219563779871131138, 217874930010867458, 217874930010883842, 74327124565231107, 291058423955654146, 72624976670311169, 73764174611826179, 145258818698429827, 72638274707080707, 219576974010664066, 217892522196927746, 72629374716822145, 74331522611758339, 73187926623732353, 72624976670311041, 73759776565314947, 217312014689846531, 72633876660585859, 1456409535545760658, 435745531240024582, 73755378520917379, 217303218596840835, 72625080567563780, 366551374170900739, 217897126401787010, 217888364668503298, 217888295949043074, 145830701911115138, 73777505921795330, 219564020389233922, 217875204888724866, 217875101809509890, 72625079749493377, 148087244459363077, 219563882950297090, 217875033090049794, 72625045389771521, 74327227644397059, 291058527034820098, 72625045389771521, 73764277690992131, 145258921777579395, 72638377786246659, 219585770103637378, 217896920243373570, 217888124150368002, 72633772763316993, 74340318704715267, 219563779871098626, 72624976672391937, 72624976670294785, 74327124565198595, 73187926623715969, 72624976670294785, 73764174611777155, 217316412736308739, 72638274707048067, 73759672670142977, 290517464234739074, 72633772763316865, 74331522611709315, 73750876577137281, 290499906408433411, 73759776567379587, 217312014689814019, 72633876660536964, 510054925359974918, 435745531510475527, 73755378520868356, 217303218596791812, 72625011300582018, 219585907542590338, 72638239529288065, 72633875842515329, 72633841482793473, 74340421783946243, 73750979656335745, 290500112566862978, 72625079749509633, 74327262004151427, 511752742298225285, 290500009487648131, 73764243331269891, 217320845142574211, 72642741473035524, 73759672670159361, 72638170809827841, 290513100547966339, 74335886298498307, 292188756268696963, 145249953069990529, 74327124567311748, 72624976940843522, 72638274707064324, 510054856642627847, 217874930285593860, 74318328476403076, 289360812636833156, 72625011302679170, 511778856242546566, 290513066460873731, 218446676329923715, 74335886300595459, 291058424228250755, 217874930283496579, 74327090209670404, 289373938054776068, 72629374989451906, 291621305462211843, 290495405557466372, 73187926896362114, 144682570980868738, 72624976942940802, 293354689561691522, 1016869772720050567, 1088874694084416135, 1161499190521582471, 363147220660668163, 363147220929071107, 291089626893256579, 75484227407562500, 1025199776696652423, 1089376175273366407, 363125231770273539, 363125265056302979, 363125265326802947, 291067671288891395, 73759949966214146, 365939809738688259, 435745638591137667, 435750035566020611, 363692441796495491, 145817406565205122, 73759847155450882]

/-- Packed weights, chunk 3. -/
def ms9C_W3 : List ℕ := [438564783990949891, 435750034492311683, 217875034426000514, 145817440388088962, 73759846618596482, 219000934332810370, 217875034425984386, 72625011564823041, 73759846618563842, 218437950019667074, 72625011564823041, 73196896665158786, 289950498489256069, 72633981339911299, 1097942092676682631, 363168868638000899, 435208905118091139, 435771853999884291, 363714260230359171, 145826133938750594, 73772938215769090, 366507020568135555, 435749865377941507, 435749864035797123, 217874932152091778, 145817338114180226, 73759744344687746, 438564612460726403, 217874931346834562, 217874931615237378, 145817337577325826, 73759743539397762, 219000831522047234, 217874931615221122, 145817337577293186, 73759743807800578, 290495475606570242, 72624977205084801, 146960970070559237, 289950258239555845, 72638276309320963, 438604193537116163, 435793841816553603, 217888124949496962, 217888124949464322, 145830530911552770, 73772936873624706, 219563780670227586, 217874930809980162, 217874930809947522, 145817336772035970, 148086868098419205, 219563780670178690, 217874930809914882, 217874930809931266, 148086868366805765, 73187926890086913, 72624976936665729, 73764175410873731, 145258819495363843, 72638275504031107, 219581372856173826, 217896921042421122, 217888124949415426, 217888124949415426, 148671808552684293, 219563780670146050, 217874930809882370, 217874930809898754, 74327125364246019, 291058424754669058, 72624976936649473, 73764175410841091, 145258819763783043, 72638275772433923, 219576974809678978, 217892522995942658, 72629374983160449, 74331523410773251, 73187926890070657, 72624976936649345, 73759777364329859, 217312015755199747, 72633877725939075, 1456409575230167954, 435745533370731014, 73755379586270595, 217303219662194051, 72625081632916996, 365984060249884419, 363173742889043843, 435772331278125059, 435772193839204483, 217888295942833282, 145830701904921730, 73773142226732162, 438565090812676099, 435750375405340803, 217875101803349122, 217875136163054850, 145817542125143298, 73759948087215234, 219563882944136322, 217875033083888898, 217875033083856258, 145817439045944706, 148087072646236677, 219563882944087426, 217875033083823618, 217875033083840002, 148087107005926149, 73187960981389825, 72625011027968641, 73764277684782467, 145258921769272579, 72638377777939843, 438608590241482883, 217896920237212802, 217888124144207106, 217888124144174466, 145830530106262914, 148113254766873093, 219563779864937730, 217874930004690306, 217874930004657666, 217874930004674050, 148086866487839493, 219563779864888834, 217874930004625026, 72624976668230273, 74327124558988803, 291058423949411842, 72624976668230273, 73764174605583875, 145258818690090371, 72638274698757635, 219585770097395074, 217896920237131266, 217888124144125570, 72633772761236097, 74340318698472963, 219563779864856194, 217874930004592514, 218442278004524930, 74327124558956163, 73187926621635201, 72624976668214017, 73764174605551235, 217316412727985667, 72638274698708611]

/-- Packed weights, chunk 4. -/
def ms9C_W4 : List ℕ := [73759672668078593, 72633772761235969, 72629374714724993, 74331522605483395, 73187926621635201, 290499872042452739, 73759776559040003, 217312014681490819, 72633876652213764, 1529597461854952979, 435745565853551239, 73755378512545284, 217303218588468740, 72625011298501250, 219585976255759490, 217901558801761538, 217888364662228354, 217888295942751746, 72629443434185345, 148117996410538757, 219564020382958978, 217875204882433538, 72625079747412609, 72625079747412609, 74327296357582339, 219563882944022146, 217875033083758466, 72625045387674369, 74327227638122115, 73187995341095553, 72625045387674369, 73764277684717187, 217316515807135235, 72638377777874563, 219585770097346050, 72638170807730817, 217888124144076674, 72633772761219841, 74340318698440323, 219563779864807298, 290499906402158722, 508374836677235077, 74327124558923651, 511189586444340997, 290495473995892867, 73764174605502339, 217316412998469251, 72638274698676100, 219581372050851202, 508418817142344837, 289950116228515587, 74335920651945475, 220131127864739587, 290499906402158467, 74327124558939908, 217312014951974532, 72638309328946948, 510054925345327879, 217874964905395716, 72625011298484866, 72625011298484866, 72625011298484994, 73196791434117505, 72638239527207297, 508401637273159940, 72633841480696321, 74340421777671299, 511752948714621188, 508375352073308677, 289932730200900995, 74327261997876483, 220126867257181571, 290500009481373187, 74327193278416260, 217320879493940484, 72642741464663428, 73759672668062209, 217901352643347843, 290513100541691395, 74335920651961732, 292188756262422019, 145249953065796225, 74327124558939780, 72629409344995970, 72638274969224836, 291058424490427652, 217874964905395588, 73187961251906178, 144682605336412802, 72625011298484866, 584399434578987142, 581030531222030599, 509522727357745543, 74335886562755844, 655304775061309831, 290499906943255812, 74327090469750148, 144686969023185410, 72629374985257602, 291621305724372228, 290495405817546116, 73187926892167810, 144682570976674434, 72624976938763010, 365984098369554435, 363173781277132803, 435209419710695683, 217888298090185858, 217888297553315202, 72629444239458817, 73773144105633026, 366507535160740099, 217875207029867650, 217875138578826498, 217875138041972098, 72625080552686209, 148087282562435717, 219563885359875330, 217875035768063362, 217875035231192578, 217875035231192578, 148087111302712069, 219563884286150146, 217875034694321922, 72625011833225985, 74327228980250115, 291058528639092226, 72625011833225985, 73764279295264259, 145258957471073667, 72638413748160003, 219585772244780162, 217901320699462914, 217888126828381570, 217888126291510786, 217888126291510786, 148117657110121221, 219563782549112194, 217874932957283842, 217874932420413058, 72624977741922945, 74327126706341379, 219563781475370626, 217874931615106946, 72624977473487617, 74327126169470595, 73187927426908801, 72624977473487617, 73764176484484739, 217316414338483715]

/-- Packed weights, chunk 5. -/
def ms9C_W5 : List ℕ := [72638276577642115, 219585770902619650, 217901319088866946, 72633773298074369, 72633773298074369, 74340319503697539, 73750877111894785, 290499873116113026, 72624977205052289, 74327125364164483, 73187927158473473, 290495474801150083, 73764175679195011, 362575267658714503, 72638275772352388, 73759673204916865, 72633773298074241, 289950117033772803, 74335921725638147, 220131128669996803, 145249919242912513, 74327125632616196, 217312050116953732, 72638310134187780, 510054961315564295, 217875000070374916, 74318363901429380, 289360848061859460, 72625011835339522, 219585976255726978, 217901558801728898, 217888399021934082, 217888330302457602, 72629477793907457, 74340490497082883, 219564054742664706, 217875239242139266, 217875136162924418, 72625079747396353, 74327330717288067, 73750945294500609, 290495611703249026, 72625045387658113, 74327227638073219, 73187995341079297, 290495577075058819, 73764312044406659, 362579869984607623, 72638412137564036, 219590168143824642, 217901318283560834, 289950150856657026, 72633772761203585, 74340318698391427, 220131162492881026, 508374836677137157, 290499906670545411, 74327124558874755, 291625806577387651, 290499906670545155, 74327124558874628, 217316412729984900, 72642707375409284, 73759672668045953, 290521896903100163, 290513100810078083, 74898870605317891, 292188756530808707, 145249953334215425, 74327124558874628, 72625011298452226, 72629409344979714, 291058458581665284, 217874999265085060, 73187961251889922, 144682605336396546, 72625011298468738, 73196791434101249, 508427991192390020, 72633875840418305, 289945924340385283, 74344854183871747, 73750979654238721, 290500181548451203, 290500112828974595, 74327296357565827, 292188859610023427, 145249987693953665, 74331625684600452, 72629443704701570, 72642776094885508, 219590202503562755, 290526294949611011, 145254351380726401, 74903268651828868, 145812903287636609, 145249953334215425, 74327124827326212, 72629409344979586, 72629409344979714, 291621408803538308, 290495508896695812, 73187961251889794, 144682605336396418, 72625011298468610, 584403832627513735, 290517464501060868, 219014058683270532, 74903234562639364, 363679002573014404, 145249953336328834, 146384684507612804, 144686969023169154, 72629374985241346, 364241849715672580, 290495440177219204, 73187926892151554, 144682570976658178, 72624976938730242, 73196826330693889, 72633876377272577, 217888400632546050, 72629444239475073, 72629478599213441, 74340525930562435, 219564056353276674, 72625114912440705, 217875138310407042, 72625080552702337, 74327366419202947, 73750946368242049, 72625046461399425, 289932629537555587, 74327263608439811, 220126834508006531, 145245590184313345, 74327263340004484, 217320949289190404, 72642845888103556, 73196723519930753, 217901320431043458, 72633773834944897, 289945720597873795, 74344718355530755, 73750877648765313, 290499909623334019, 290499909086463107, 74327126706357379, 292188758141420675, 145249953871086081]

/-- Packed weights, chunk 6. -/
def ms9C_W6 : List ℕ := [74331558575736068, 72629409881850242, 72642708717585668, 219590169217565827, 290526295754916995, 145254351649161729, 74903303816873220, 145812903556071937, 145249953602650625, 74327159992370564, 72629409613414914, 72629409613414914, 145245555289817474, 290495543793304708, 73187961520325122, 144682605604831746, 72625011566903938, 73201223840350593, 72638273886929281, 217888433650107523, 144691470146781697, 74344888543609988, 219564089370838147, 290500215908189315, 145250022053691905, 74894678717236484, 145812937647374849, 145249987693953537, 74331660044354948, 72629443704717826, 72629443704717826, 73764105342730753, 145258749427237377, 145254351380726273, 74907666698356100, 145812903287636481, 145249953336312322, 74894507186996741, 72629409344979458, 72629409344979586, 291621408535102724, 290495508628276485, 73187961251889794, 144682605336396418, 72625011298468482, 292206314092889092, 290517464232641668, 291076050767725700, 146960828332147972, 364246350572962948, 145249953336328706, 146384718598931845, 144686969023169026, 72629374985241218, 364241883806991620, 290499837955310981, 73187926892151426, 144682570976658050, 72624976938746626, 584984683463526021, 581052898604189318, 581593927312967430, 219022992213132291, 74344853915436035, 656998434745845510, 290500112831087619, 291067426471281667, 74894678719349892, 363687867383415811, 290504407800480900, 73192393658139138, 433493730060813444, 145263354177553796, 364826858350560259, 363142440896562179, 291076050767709316, 73196757344911874, 364246350572946564, 145249953336328706, 73192359298400770, 434056576935019780, 72629409344979586, 364804970662478980, 363116121070650628, 73187960983454338, 144682605067960962, 72625011030033026, 292769263507342339, 363146838139880580, 145254351114404354, 146965260201526660, 145812903021314562, 145249953067893250, 73192359029965442, 144686968754733698, 72629374716805762, 364809231270053252, 145249918708155010, 73187926623715970, 144682570708222594, 72624976672408322, 146398086156026625, 1016869807706035079, 1088874694716904583, 363147222036072195, 363147220966524931, 363147220960233603, 145263355800634498, 73773109760541698, 1025199777329140871, 363125403333773059, 363125232074049411, 435182859402168323, 363125265357949187, 145817509661033602, 73759950251279362, 365939810042464131, 435745638899075075, 435750035873941635, 217875035247920386, 145817406852351234, 73759847172064386, 438564784298870915, 217875034446808194, 217875034444711298, 72625011573146113, 73759846637290754, 219000934345262466, 217875034708952578, 217875034440517122, 147524125942975109, 73187961524470273, 72625011571049089, 146956777945156229, 289950498788837765, 72633981356524803, 365983618438350595, 363168868941776771, 435208905426028547, 435771854307805315, 217888126308238594, 145826134225896706, 73772938232382594, 366507020876072963, 435749865417427075, 217874932172899458, 217874932170802434, 72624977750278657, 73759744363382018, 219563781227857026]

/-- Packed weights, chunk 7. -/
def ms9C_W7 : List ℕ := [217874931638125826, 217874931636028802, 145817337598100866, 73759743828608258, 219563781490001282, 217874931631834754, 72624977479746177, 148086870010612613, 73187927433167361, 72624977211310721, 73764176232777091, 145258820585702659, 72638276594369923, 438608591623112835, 217896921063277698, 217888124972352770, 217888124970255746, 145830530932327810, 73777335209346306, 219563780693083394, 217874930834916738, 217874930830722562, 217874930832819714, 148086868412582661, 219563780686792194, 217874930826528514, 217874930828625666, 74327125380892163, 291058424773395970, 72624976944972545, 73764175429568003, 145258819782509955, 72638275791160835, 219585770913056130, 217896921052792322, 217888124961867522, 72633773035897601, 74340319514134019, 219563780682598146, 72624977211310849, 72624976942875393, 74327125376698115, 73187926896296577, 72624976942875393, 73764175423276675, 217316413814146563, 72638275786966659, 73759672940642817, 290517465046238594, 72633773035897473, 74331523423208835, 73750876849717889, 290499872860210947, 73759777647298179, 217312015769732611, 72633877740455556, 510054961606953478, 435745568025873159, 73755379600786948, 217303219676710404, 72625011573162626, 365984094647044099, 363173777556719619, 435772365677348995, 217888295963640962, 217888295961544066, 72629443442524673, 73773142245426434, 438565125211900035, 217875204903322754, 217875136185943298, 217875136183846274, 145817542145918338, 73759982467728642, 219563882966992130, 217875033108825474, 217875033104631298, 217875033106728450, 148087107051703045, 219563882960700930, 217875033100437250, 217875033102534402, 74327227654800899, 291058527047304706, 72625011036275457, 73764277703476739, 145258956147721603, 72638412156372483, 219585770118235266, 217901318306579714, 217888124169143682, 217888124164949506, 217888124167046658, 148117652859112197, 219563779889874306, 217874930031707650, 217874930027513474, 72624976678634113, 74327124581877251, 219563779883583106, 217874930023319426, 218437879976757122, 74327124577683075, 73187926629958273, 72624976676537089, 73764174626358915, 217316412748793347, 72638274719516291, 219585770107749890, 72638170813973121, 217888124156561282, 72633772767462145, 74340318710924931, 219563779877291906, 290499872057002114, 508374836702204293, 74327124573489027, 511189586469310213, 290495474008377475, 73764174620067715, 217316447370675843, 72638274715322244, 219581372063335810, 508418817167314053, 289950116241000195, 74335920666510851, 220131127877224195, 290499872057001859, 74327124575586052, 217312049326261892, 72638309343512324, 510054959732099847, 217874999279683076, 72625011304727170, 72625011304727170, 72625011304727298, 219585976259888514, 217901558807971202, 217888399028176386, 217888330308699906, 72629477798068993, 74340490503325187, 219564054748907010, 217875239248381570, 217875136169166722, 72625079751557889, 74327330723530371, 73750945298662145, 290495611443153026, 72625045391819649]

/-- Packed weights, chunk 8. -/
def ms9C_W8 : List ℕ := [74327227644315523, 73187995345240833, 290495577081301123, 73764312052729731, 362579870265511303, 72638412145887108, 219590168150066946, 217901318289803138, 289950150596561026, 72633772765365121, 74340318704633731, 220131162232785026, 508374836689621765, 290499906410449411, 74327124567197827, 291625806317291651, 290499906410449155, 74327124567197700, 217316413004646276, 72642707383732356, 73759672672207489, 290521896643004163, 290513100549982083, 74898870613640963, 292188756270712707, 145249953069957889, 74327124567197700, 72625011300532994, 72629409349141250, 291058458856326660, 217874999273408132, 73187961256051458, 144682605340558082, 72625011302630274, 73196791438262785, 508427991204874628, 72633875844579841, 289945924346627587, 74344854192194819, 73750979658400257, 290500181288355203, 290500112568878595, 74327296365888899, 292188859349927427, 145249987429696129, 74331625692923524, 72629443706782338, 72642776103208580, 219590202509805059, 290526294689515011, 145254351116468865, 74903268660151940, 145812903023379073, 145249953069957889, 74327124569310980, 72629409349141122, 72629409349141250, 291621408811861380, 290495508905018884, 73187961256051330, 144682605340557954, 72625011302630146, 584403832908417415, 290517464775722244, 219014058957931908, 74903234570962436, 363679002847675780, 145249953340490370, 146384684515935876, 144686969027330690, 72629374989402882, 364241849723995652, 290495440185542276, 73187926896313090, 144682570980819714, 72624976942891778, 365984098635827331, 363173781543405827, 217888401169368322, 217888298358588802, 217888332181456386, 217888297821718018, 148113670839306885, 219564056890098946, 217875207298270466, 217875138847229314, 217875138310358658, 72625080552669825, 148087317458963333, 219563885628278146, 217875035768014338, 217875035231143682, 217875035499579138, 74327229785507331, 219563884554536706, 72625046192931585, 72625011833193217, 74327229248636675, 73187961786614401, 72625011833193217, 73764279295215235, 217316551777388035, 72638414016546435, 219585772513183106, 217901320967865730, 217888126828332546, 217888126291461890, 217888126559897346, 74340320845825539, 219563782549063170, 217874932957234818, 217874932420364162, 217874932422477698, 74327126974727811, 219563781475321730, 290495475876956290, 508374839898263941, 74327126437857155, 511189589665369861, 290495475606407299, 73764176484435843, 217320847013119619, 72638276846028676, 219590168949081858, 217901319088818050, 289950117304273026, 72633773298041729, 74340319503648643, 220131128940497026, 508374838287651589, 290499873118161411, 74327125632551043, 291625773025003651, 290499873118161155, 74327125632550916, 217316448161302404, 72642708449085572, 73759673204884097, 290521863350716163, 290513067257694083, 74898871678994179, 292188722978424707, 145249919244993281, 74327125632550916, 72625011566871298, 72629409881817858, 291058494012982788, 217875000338761348, 73187961788728066, 144682605873234690]

/-- Packed weights, chunk 9. -/
def ms9C_W9 : List ℕ := [72625011835306882, 219590408661943810, 217901593161418370, 217888399021885186, 72633875840385793, 72629477793874689, 74340524856772355, 219564054742615810, 217875239242090370, 289932764831090818, 508375248993898885, 74327365076977539, 220126867527633026, 508375042835469061, 290495611705297411, 74327261997762691, 291621511612139651, 290495611705297155, 74327261997762564, 217320948213286788, 72642844814297220, 73764070714524417, 217905750960310402, 508401224956105477, 289950150858705411, 74344716744853635, 511752536397566725, 290499906672593539, 290499906672593667, 74327124558809475, 292188756532857219, 145249953336296449, 74331557235607812, 72629409344947074, 72629409344947074, 220153152727484291, 290526294951659523, 145254351382807425, 74903303282051076, 145812903289717633, 145249953336296321, 74327159189096580, 72629409344946946, 72629409344947074, 291621443163211524, 290495543256369028, 73187961251857282, 144682605336363906, 72625011298435970, 219590374572754178, 508428059911768837, 289950391376872963, 289950322657396355, 74344888543544835, 220131403013096963, 290500215910237827, 145250022055772801, 74894678987720324, 145812937649455745, 145249987696034561, 74331660314822404, 72629443704685186, 72629443704685314, 220153152727484035, 145258749429318273, 145254351382807297, 74907666968823556, 145812903289717505, 145249953336296194, 74894507189028869, 72629409344946946, 72629409344946946, 291621408803473028, 290495508896630533, 73187961251857154, 144682605336363778, 72625011298435970, 292769264312583428, 653659905665944456, 291076051036096004, 146960828600501892, 364246350841333252, 145249953336296066, 146952066867218181, 144686969023136514, 72629374985208578, 364241884075345540, 363120382215014149, 73187926892118786, 144682570976625410, 72624976938697602, 73196826330677505, 217901594772030338, 217888435260670850, 217888332452004866, 72629478599180801, 74340526198948867, 219564090981401474, 72625114912407937, 508375253825734789, 289932732348286083, 74327366687589379, 73750946368209281, 290495614389650563, 290495613852779779, 74327263876809859, 292184462907737347, 145245590186394113, 74327263610488068, 72629478332858882, 72642846156473604, 219590170293371906, 508427618067007621, 289950153543058563, 289950153006187779, 74344718623900803, 220131165179282563, 290499909893817603, 145249954141602305, 74894509336511748, 145812903826588161, 145249953873166849, 74331558846219652, 72629409881817602, 72629409881817602, 220153153532790019, 145258749697753601, 145254351651242497, 74907702133867908, 145812903558152705, 145249953604731522, 74894507994334725, 72629409613382146, 72629409613382274, 291621443700081924, 290495578152977797, 73187961520292482, 144682605604799106, 72625011835306626, 73201223840317953, 217901593429853315, 289950425736611075, 144691470148862465, 74344922905396484, 220131437372835075, 145250056415511041, 145250022055772673, 74894713079022980, 145812937649455617, 145249987696034434]

/-- Packed weights, chunk 10. -/
def ms9C_W10 : List ℕ := [74894610268243461, 72629443704685058, 72629443704685186, 73764105344811521, 145258749429318145, 145254351382807170, 74907701328561669, 145812903289717378, 145249953336296066, 74894507189028485, 144687003382874754, 72629409344946946, 364241952526386565, 290499941304993285, 73187961251857026, 144682605336363650, 72625011298435843, 292769264314696836, 363142440898610436, 145254351382807042, 146965226649126405, 145812903289717250, 145249953336296066, 73192359298368130, 144686969023136386, 72629374985208578, 364804834030880261, 145249918976557698, 73187926892118786, 144682570976625410, 72624976940811011, 292778231935861635, 653677875270125446, 291080654970487811, 219027424619332611, 74912236545590532, 364809506682635267, 653625270781233287, 291067460833068164, 73192428017844738, 364250851698623620, 145249987696034306, 73192393658106370, 216744631512105474, 72629478064423554, 365394206350443523, 363146838945121412, 145254351382807042, 73196757344879106, 145812903289717250, 145249953336295938, 73192359298368130, 216744597420802690, 72629409344946818, 145808539334509058, 145249987427598978, 73187960983421570, 144682605067928194, 72625045391852290, 365394239906989316, 145258749160882690, 145254351114371586, 73201155122954882, 145812903021281794, 145249953067860610, 73192359029932674, 144686968754700930, 72633772765397762, 146375818614964866, 145249918708122242, 73750876579218178, 216740164748231426, 72624976672375683, 365984098925249411, 217897162913137026, 217884003401777666, 217883900324659714, 72629444245733633, 72629444245733633, 147550721177420933, 219001107215598082, 217875207310852610, 217875138861924866, 72625080558960897, 72625046199222529, 73759984875274883, 219563885642957314, 72625012376355073, 217875035518468738, 72625012110016769, 74327230066524803, 219563884573426306, 72625011841581313, 72625011841581441, 74327229263315587, 511748313131894405, 290495578702414723, 73764279576232707, 217316552056324739, 72638414029144836, 219022822572343810, 217901320982561282, 72629376063127809, 217888126578786946, 72629375796789505, 74340321126843011, 73187927970038017, 217874933244560002, 72624977750278401, 72624977750278401, 74327127257842307, 73750877388685569, 508374839946495493, 289932525676053379, 74327126454633219, 220126731445519235, 290495475893732227, 74327126720971524, 217316414887904004, 72638276860723972, 219590168967971458, 72638171352940801, 72633773308526849, 289945719010280323, 74344717835371267, 73750877122347265, 290499873145422595, 290499873141228419, 74327125653537539, 292188722995200899, 145249919251284353, 74327125651440516, 72629409619673474, 72642708465861508, 219590168961663875, 290526261407712131, 145254317295698305, 74903269738103684, 145812869202608513, 145249919249187201, 74327125915681796, 72629409886011778, 72629409886011778, 145245555828752642, 290495544338498436, 73187961792921986, 144682605877428610, 72625011841597826, 73196825800098049, 72638273893187841]

/-- Packed weights, chunk 11. -/
def ms9C_W11 : List ℕ := [217888433400513154, 72629477802262785, 72629477802262913, 74340524871451267, 219564089121243778, 72625114115490049, 508375249042130437, 289932730223870851, 74327365093753603, 73750945304953089, 290495611732558595, 290495611728364419, 74327262018749187, 292184461582336899, 145245589655814529, 74327262016652164, 72629443710976386, 72642844831073156, 73201120769491201, 508427613283403269, 289950150885966595, 289950150881772419, 74344716765840131, 220131162522190595, 290499906704049027, 145249953346781569, 74894507212096388, 145812903296008577, 145249953344684417, 74331557254480900, 72629409351238018, 72629409353335170, 220153152740066179, 145258749433512321, 145254351387001217, 74907701341144068, 145812903293911425, 145249953342587266, 74894507203707909, 72629409349140866, 72629409351238018, 291621443173696388, 290495543268967301, 73187961258148226, 144682605342654850, 72625011304727042, 439180851966756485, 217901593169806211, 289950425742902147, 144691470150959489, 74344923178025860, 220131437379126147, 145250056417608065, 145250022057869697, 74894713353749508, 145812937651552641, 145249987698131330, 74894610274534405, 72629443706782082, 72629443706782082, 73764105346908545, 145258749431415169, 145254351384904066, 74907701334852613, 145812903291814274, 145249953338392962, 74894507197416581, 144687003384971650, 72629409349140994, 364241953069564933, 290499941577622533, 73187961256051202, 144682605340557826, 72625011302629891, 292769264585229060, 363142441171239812, 145254351384904066, 73196722987237762, 145812903291814274, 145249953338392962, 73192359302562306, 144686969025233282, 72629374989402626, 145808470885564802, 145249918980751874, 73187926896312834, 144682570980819458, 72624977211343363, 73196826599112961, 72633876645691649, 72629513227354369, 72629478867616129, 289945926489932675, 74340560825025283, 73188065134264577, 72625115180843265, 217875139117761411, 289932766978573187, 74327401315762948, 219563885898810243, 290495614658085763, 145245590454829441, 74327264413696900, 145808540139815297, 145245590186393985, 74327298236564484, 72629478601294210, 72629478601294210, 73201121834844545, 217901321238397827, 289950153811493763, 144691402234691969, 74344719160787844, 220131165447717763, 145249954678473089, 145249954410037633, 74894509602849796, 145812903826588033, 145249954141602178, 74894509068076037, 72629409881817474, 72629410150252930, 73764105613246849, 145258749697753473, 145254351651242370, 74907702133867525, 145812903558152578, 145249953604731266, 74894508262769797, 144687003651309954, 72629409881817602, 364242022317523973, 290499976467940357, 73187961788727810, 144682605873234434, 72625011835306499, 219590443292230531, 217906025838216067, 144691504508600705, 144691470148862337, 74349355309548548, 73755412331004289, 145250090775249281, 145250056415510914, 74894747707196421, 145812937649455490, 145249987696034178, 74894644627981445, 144687037742612866, 72629478064423426]

/-- Packed weights, chunk 12. -/
def ms9C_W12 : List ℕ := [73764105344811393, 145263147475829122, 145254351382806914, 74912099375072389, 145812903289717122, 145249953336295938, 75461889819231494, 144687003382874627, 72629409344946691, 364241987154576518, 145249953336295938, 73187961251856899, 144682605336363523, 72625045928723075, 364831290756776836, 145258749429318018, 145254351382806914, 146965261006767238, 145812903289717122, 145249953336295938, 73192359298384386, 144686969023136258, 72629374985224707, 364809232075293830, 145249918976573954, 73187926892134915, 144682570976641539, 72624977209246339, 292778266293502595, 653682307674293767, 291080689328145156, 291085018657276804, 73201224110866818, 364809541040292612, 363125123588375428, 145250022055772546, 73192428017844610, 145812937649455490, 145249987696034178, 73192393658106242, 216744631512105346, 72629478064423426, 365394240710198148, 145258749429318018, 145254351382806914, 73196757344878978, 145812903289717122, 145249953336295810, 73192359298368002, 216744597420802562, 72629409344963074, 145808539334508930, 145249987427598850, 73750945296597506, 216740233465610754, 72625045660287619, 146384649067725186, 145258749160882562, 145254351114371458, 73201155122954754, 145812903021281666, 145249953067860482, 73192359029948930, 216748960839156226, 72633807125136003, 146375818614964738, 145249918708138498, 73755274625729155, 217303114701652611, 72624976672375555, 1609168196529835020, 581057471397856388, 1743656440901733773, 581598363204568325, 437487641359926533, 74344958871536387, 1826880675031354765, 1815626315871899278, 581567646137435397, 219009937123115651, 74894749047259907, 657002699377722629, 290504444305539715, 291067428350264067, 74894646504932227, 145250022324207873, 290504478128407299, 146389324412306307, 433493766029001731, 145263424773899268, 657613786785629445, 653681933743670533, 291080450959540867, 291084883097355011, 74912101252023171, 364809302671688323, 363124885754544899, 291067291448181507, 146952103372342147, 364250784587645699, 290504340960002947, 146956535512253443, 216744597957673345, 72629410150253058, 146380251289649409, 363146874108052227, 291643468560810883, 73196757613314433, 436866964357464963, 363124918776316803, 146952136662533124, 216744597689237889, 72629409881817602, 145808505509544321, 145245555556123009, 73750911742149122, 216740199911162370, 72625046195061250, 658185872673457413, 363155840926024323, 363142681414664963, 291085053016998659, 146974262987670403, 365376889042305795, 363125157948097283, 291067495192806275, 147519689745056771, 436875828096222083, 363129418828301187, 146956636714517508, 216744631780540801, 72629478064423426, 365398638756692739, 363151236991632259, 363705425482302339, 147532643368518660, 437434277194449795, 363124883342836740, 73192359300465154, 216744597420802562, 72629409344963074, 145808505241108865, 145249953336295938, 73750911205294594, 216740199374307842, 72625045926625922, 365394241242874883, 145258749695656321, 145254351649145217, 73201155657728514]

/-- Packed weights, chunk 13. -/
def ms9C_W13 : List ℕ := [145812903556055425, 145249953602634242, 73192359564722690, 216748961373913602, 72633807659909762, 146375819149738498, 145249919242912258, 73755275160502914, 217303115236426370, 72624977207149186, 292782698695557891, 363155841188168451, 363142715768128387, 291089451059331971, 146974297343214596, 365376923395769219, 363125157943919491, 363692471852549123, 73192462375485954, 145812937647358337, 363129419088348164, 73192428015747586, 216744666138182146, 72633876108853762, 365961588705936259, 435776213651375107, 363705425742349316, 73201155389293058, 437434277454496772, 145249953602634242, 73192359296287234, 216744597418721794, 72633841749115522, 146375887332344322, 145249987425518082, 73755343609447042, 217303183685370498, 72625045656093314, 365965986215576580, 145263147205296642, 145258749158785538, 73764105074295298, 146375852972605954, 145249953065779714, 73759707027784322, 217311945150218882, 72633807120941698, 218433412650811906, 217870462697390722, 73755274621534850, 217303114697458306, 72624976668197635, 951558748030715015, 1016869808249603207, 363142961160208771, 363147222038315395, 435204815006712323, 217320949838659842, 72629444245766273, 73773109762720002, 365377168787849603, 363125403604451715, 363125232076308995, 435182859404444163, 217875103699058946, 72625046201368705, 73759950251360514, 365939810044723715, 435745638901350915, 217875000624038146, 217875000890392834, 72625011841630337, 73759847442694402, 219563849947431170, 217875034449002754, 72625011573194881, 72625011573194881, 73759846639485186, 73187961524519041, 217875034440663426, 72625011571114113, 148082677852226181, 73187961524519041, 72625011571114113, 73759881265578371, 145258923394482435, 72633981358735747, 365983618440593795, 363168868944036355, 435208905428304387, 217883727997583618, 217883728263938306, 72629375528403073, 73772938503012610, 366507020878348803, 217874932709867778, 217874932175094018, 72624977750327425, 72624977481891969, 73759744365576450, 219563781230051586, 217874931640336642, 217874931636158722, 72624977213472897, 148086870021309061, 73187927433232513, 72624977479811201, 72624977211375745, 74327126186312067, 73187927164780673, 72624977211375745, 73764176234971523, 145258820585800067, 72638276596564355, 219022820970217730, 217896921065472258, 217888124974563586, 217888124970385666, 72629374991548545, 148113256421327493, 219563780695294210, 217874930837143810, 217874930832966018, 72624976947134593, 74327125387297155, 219563780686938498, 217874930828804482, 72624976945053825, 74327125383119235, 73187926898458753, 72624976945037441, 73764175429681539, 217316413820535171, 72638275793371523, 219585770913186050, 72638171080376449, 72633773035978881, 72633773035978881, 74340319516361091, 73750876849799297, 72624976942956673, 72624976942956673, 74327125376844163, 73750876849782913, 290499872860373507, 73764175693955459, 217316413816373635, 72638275787112836, 73759672942788737, 72638171082457217]

/-- Packed weights, chunk 14. -/
def ms9C_W14 : List ℕ := [290513066999857667, 74335921471914371, 292188722720588291, 145249919249236225, 74327125647344132, 72625011573194882, 72638275789193732, 510054961879745287, 217874965991686532, 74318329824854532, 289360813985284612, 72625011841646850, 365984094917739011, 363173777558995459, 217883966636704002, 217888295965835522, 72629443442573441, 72629443442573441, 73773142247620866, 219001070450524418, 217875204905517314, 217875136188154114, 217875136183976194, 72625045396078721, 148087313208246917, 219563882969202946, 217875033111052546, 217875033106874754, 72625011038437505, 74327227661205891, 219563882960847234, 217875033102713218, 72625011036356737, 74327227657027971, 73187960989761665, 72625011036340353, 73764277703590275, 217316550185746819, 72638412158583171, 219585770120429826, 217901318308790530, 217888124171370754, 217888124167192962, 72629374725210241, 74340318721524099, 219563779892101378, 217874930033951106, 72624976678699137, 72624976678699137, 74327124584104323, 73750876583444609, 290495474014863746, 72624976676618369, 74327124579926403, 73187926630023297, 290495474014847491, 73764174626488707, 217316412751004035, 72638274721743236, 73196722720948353, 72638170814038145, 72633772767543425, 72633772767543425, 74340318713168259, 73750876581363841, 508374836702659461, 289932524055183875, 74327124573667715, 220126729830892035, 290499872057180675, 74327124575748612, 217316447372919172, 72642707390169604, 73759672674353281, 217901318296224259, 290513066196664835, 74335920668721668, 292188721917395459, 145249918712365313, 74327124575732228, 72629409351287042, 72638309345739268, 291058493224550788, 217874999279796740, 73187961258197250, 144682605342703874, 72625011304775938, 73196825795952769, 72638273889058945, 217888399028322690, 72629477798150273, 72629477798150273, 74340524863193475, 219564054749053314, 72625114111361153, 72625079751639169, 72625079751639169, 74327365083414915, 73750945298743425, 72625045391917185, 289932627128107523, 74327262006329731, 220126832903815683, 145245589383250177, 74327262006313476, 217320948490256772, 72642810460996100, 73201120765378689, 72638170811957377, 72633772765462657, 289945718188425731, 74344716753420675, 73750876579283073, 290499906410709507, 290499906410676739, 74327124567392772, 292188756270891523, 145249953070022913, 74327124567392772, 72629409347108994, 72629409349206274, 219590168150213123, 290526294689645059, 145254351116517633, 74903268660298244, 145812903023427841, 145249953070022913, 74327158929195524, 72629409349189890, 72629409349206274, 291621443171697156, 290495543264870916, 73187961256100098, 144682605340606722, 72625011302695170, 73201223844544641, 72638273891123329, 217888433388012035, 144691469882556673, 74344888552014340, 219564089108742659, 290500215648174595, 145250021789466881, 74894678725657092, 145812937383149825, 145249987429728513, 74331660054872580, 72629443708911874, 72629443708911874, 73764105078505729]

/-- Packed weights, chunk 15. -/
def ms9C_W15 : List ℕ := [145258749163012353, 145254351116501249, 74907666708873732, 145812903023411457, 145249953338425602, 74894506929095301, 72629409349173506, 72629409349189890, 291621408811942404, 290495508907196933, 73187961256100098, 144682605340606722, 72625011302678786, 292206314636050820, 290517464777900420, 291076051044549124, 146960828611068420, 364246350849786372, 145249953340522754, 146384718877868549, 144686969027363074, 72629374989451522, 364241884085912068, 290499838234247685, 73187926896361730, 144682570980868354, 72624976945053954, 146965468771664130, 217897162902749442, 217884003391406338, 72629444507926657, 217888297821864322, 72629444239507585, 147550721156661893, 219001107205226754, 72625115180892289, 217875138847359234, 72625080552734849, 72625046192996481, 74327332864835971, 219563885628408066, 217875036036596098, 217875035499757954, 72625012101709953, 74327230054072707, 73750911740117121, 72625011833274497, 72625011833274497, 74327229248782723, 73750911740100737, 290495578687898115, 73764313923535235, 217316552045953411, 72638414016692612, 73196723788382337, 217901320967995650, 217888127096914306, 217888126560076162, 72629375788482689, 74340321114390915, 219563782817644930, 72624978010390657, 289932526460584322, 72624977741971585, 74327127243309443, 73750877380378753, 508374839898719109, 289932525653213699, 74327126438035843, 220126731428921859, 290495475877134851, 74327126706455044, 217320847281701252, 72642709254537732, 73201121298055297, 72638171344633985, 72633773298139265, 289945718987440643, 74344717818773891, 73750877111959681, 290499873118421507, 290499873118388739, 74327125632745988, 292188722978603523, 145249919245058305, 74327125632745988, 72629409613447298, 72629409881882882, 219590168949228035, 290526261397357059, 145254317291553025, 74903269725651460, 145812869198463233, 145249919245058305, 74327125903245828, 72629409881866498, 72629409881882882, 291621444237050372, 290495544330224132, 73187961788776706, 144682605873283330, 72625011835371778, 219586010615579010, 72638273886961793, 217888433381802370, 72629477793955969, 72629477793955969, 74340524856918403, 219564089102532994, 217875239512818050, 508375248994354053, 289932730201031171, 74327365077156227, 73750945294565505, 290495611705557507, 290495611705524739, 74327261997957636, 292184461565739523, 145245589649588481, 74327261997957636, 72629443704750210, 72629478064488706, 73201120761184385, 508427613235626885, 289950150858965507, 289950150858932739, 74344716745048580, 220131162495189507, 290499906672886275, 145249953336393985, 74894507189240324, 145812903289798913, 145249953336377601, 74331557235802628, 72629409345011970, 72629409345028354, 220153152727630339, 145258749429367041, 145254351382872321, 74907701328708100, 145812903289782529, 145249953336361218, 74894507189207685, 72629409345011970, 72629409345011970, 291621443163341316, 290495543256515077, 73187961251922178, 144682605336428802, 72625011298517250]

/-- Packed weights, chunk 16. -/
def ms9C_W16 : List ℕ := [73201223840366721, 217901593161515523, 289950425736708611, 144691470148894977, 74344923173913092, 220131437372932611, 145250056415543553, 145250022055805185, 74894713347555844, 145812937649488129, 145249987696083202, 74894610268357253, 72629443704717570, 72629443704733954, 73764105344844033, 145258749429350657, 145254351382855938, 74907701328675461, 145812903289766146, 145249953336344834, 74894507189158533, 144687003382923522, 72629409345011970, 364241952794919429, 290499941573526149, 73187961251905794, 144682605336412418, 72625011298500867, 292769264583197188, 363142441167127044, 145254351382839554, 146965226917659269, 145812903289749762, 145249953336344834, 73192359298416898, 144686969023185154, 72629374985273602, 364804834299413125, 145249918976606466, 73187926892183810, 144682570976690434, 72624977209295107, 73196826599129217, 72633876645707905, 72629513227370625, 72629478867648641, 289945926489981443, 74340560827154819, 73188065134280833, 72625115180859521, 217875139115729411, 289932766978621955, 74327401315795460, 219563885896778243, 290495614658134531, 145245590454845697, 74327264415826436, 145808540139831553, 145245590186410241, 74327298238710276, 72629478601310466, 72629478601310466, 73201121834877057, 217901321236365827, 289950153811542531, 144691402234708225, 74344719162917380, 220131165447766531, 145249954678489345, 145249954410053889, 74894509604995588, 145812903826604289, 145249954141618434, 74894509068124805, 72629409881833730, 72629410150269186, 73764105613263105, 145258749697769729, 145254351651258626, 74907702133916293, 145812903558168834, 145249953604747522, 74894508262834821, 144687003651326210, 72629409881850114, 364242022321750533, 290499976470069893, 73187961788760322, 144682605873266946, 72625011835339011, 219590443292279299, 217906025838264835, 144691504508616961, 144691470148878593, 74349355311694340, 73755412331020545, 145250090775265537, 145250056415527170, 74894747707245189, 145812937649471746, 145249987696050434, 74894644628046469, 144687037742629122, 72629478064455938, 73764105344827649, 145263147475845378, 145254351382823170, 74912099375137413, 145812903289733378, 145249953336328450, 75461889817215750, 144687003382907139, 72629409344979203, 364241987156722310, 145249953336328450, 73187961251889411, 144682605336396035, 72625045928755587, 364831290758906372, 145258749429334274, 145254351382823170, 146965261008913030, 145812903289733378, 145249953336328450, 73192359300497666, 144686969023168770, 72629374987337987, 364809232077439622, 145249918978687234, 73187926894248195, 144682570978754819, 72624977209278851, 292778266295615875, 653682307678536583, 291080689332355460, 291085018659406340, 73201224110883074, 364809541044502916, 363125123590504964, 145250022055788802, 73192428017860866, 145812937649471746, 145249987696050434, 73192393658122498, 216744631512121602, 72629478064455938, 365394240712327684, 145258749429334274, 145254351382823170, 73196757344895234]

/-- Packed weights, chunk 17. -/
def ms9C_W17 : List ℕ := [145812903289733378, 145249953336312066, 73192359298400514, 216744597420835074, 72629409347076354, 145808539334525186, 145249987427631362, 73750945298710786, 216740233467724034, 72625045660320131, 146384649067741442, 145258749160898818, 145254351114387714, 73201155122987266, 145812903021297922, 145249953067892994, 73192359032062210, 216748960841269506, 72633807125168515, 146375818614997250, 145249918710251778, 73755274625761667, 217303114701685123, 72624976672424323, 73196826603307137, 72633876920418433, 72629478873907329, 72629444514168961, 72629444247830657, 72629444247830657, 73777577063399811, 73188030780817537, 72625080827396225, 72625046469755009, 72625046201319553, 72625046201319553, 74327333145723267, 73187962063437953, 72625012378452097, 72625012112113793, 72625012110016641, 74327230068605315, 73750911750520961, 72625011843678337, 290495578708705795, 74327263895667075, 292184428562678275, 145245590192685313, 74327263891489284, 72629444514168962, 72638414301757956, 73196723794624641, 72633773843300481, 72629376065224833, 72629375798886529, 72629375796789377, 74340321128923523, 73187927972135041, 72624978018713729, 72624977752375425, 289932526481375747, 74327127259922819, 73750877390782593, 217874931644432899, 290495475900023299, 74327126727262724, 292184325753995779, 145245521473208577, 74327126725165572, 72629410156544258, 72642709539586564, 73201121308459137, 72638171355037825, 217888124978659843, 144691367346471169, 74344717839565316, 219563780699390467, 290499873147519491, 145249919253381377, 74327125657715204, 145812869204705537, 145249919253381377, 74331523968467460, 72629409888108802, 72629409890205954, 73764071257702657, 145258715342209281, 145254317295698177, 74907668055130628, 145812869202608385, 145249953608925442, 74894473917710981, 72629409886011650, 72629409888108802, 291621444247421444, 290495544609014277, 73187961795019010, 144682605879525634, 72625011841597698, 73196825802195073, 72633875848773761, 72629512164098177, 72629477804359809, 289945924631855619, 74344957281878403, 73188064071008385, 72625114117587073, 217875136192250371, 289932764854157827, 74327399457686020, 219563882973299203, 290495611734655491, 145245589657911553, 74327262022926852, 145808539609235713, 145245589657911553, 74327296646906372, 72629478070714626, 72629478072811778, 73201120771588225, 217901318312886787, 289950150888063491, 144691401437774081, 74344716770017796, 220131162524287491, 145249953348878593, 145249953346781441, 74894507214176772, 145812903298105601, 145249953344684290, 74894507212096133, 72629409353335042, 72629409353335042, 73764105349005569, 145258749433512193, 145254351389098242, 74907701343240837, 145812903296008450, 145249953342587138, 74894507205804677, 144687003389165826, 72629409353335042, 364241987167126021, 290499975945732741, 73187961258148098, 144682605342654722, 72625011306823939, 219590443298521603, 217906025844507139, 144691504510697729]

/-- Packed weights, chunk 18. -/
def ms9C_W18 : List ℕ := [144691470150959361, 74349355586355716, 73755412333101313, 145250090777346305, 145250056417607938, 74894747713487493, 145812937651552514, 145249987698131202, 74894644636369541, 144687037744709890, 72629478068617474, 73764105346908417, 145263147477926146, 145254351384903938, 74912099383460485, 145812903291814146, 145249953340489986, 75461889559200518, 144687003387068675, 72629409349140739, 364241987431383686, 145249953340489986, 73187961256050947, 144682605340557571, 72625045932917123, 364831291031486980, 145258749431415042, 145254351384903938, 146965261283574406, 145812903291814146, 145249953340489986, 73192359570997506, 144686969027330306, 72629375257837827, 364809232352100998, 145249919249187074, 73187927164748035, 144682571249254659, 72624977213440387, 73196826867548289, 72633876914126977, 72629513227354241, 289945927295238659, 144691470954168577, 74344959142068740, 73188065134264449, 217875242196992515, 289932767783879171, 144682674861146369, 74327401852633604, 73750946638758145, 145245590723264769, 145245590723264769, 74890248995275268, 145808540139815169, 145249988232904962, 74890248460518021, 72629478601294082, 72629478869729538, 219590205458416131, 217905753913098755, 144691402503127297, 144691402503127297, 74349151835456004, 73755310325530881, 145249954678472961, 145249954410037506, 74894510141817477, 145812904095023362, 145249954141602050, 74894509336511109, 144687004188180738, 72629410418688258, 73764105613246721, 145263147744264450, 145254351651242242, 74912100448813701, 145812903558152450, 145249953873166594, 75461856533250822, 144687003919745283, 72629409881817347, 364242022588039814, 145249953873166594, 73187961788727555, 144682605873234179, 72625046465593731, 73764208424026369, 72638308517183745, 144691538868338945, 145254420102283522, 74349389939819141, 73755446690742529, 145250090775249154, 145250056415510786, 74894782066934405, 145812937649455362, 145250022055772418, 75457629211689734, 144687072102351107, 72629478064423171, 145821699382739202, 145263147475828994, 145258749429317890, 74916532051870470, 146375853243138306, 145249953336295683, 73192359298367747, 144687003382874371, 72633842021745027, 364809335154492038, 145249953336295683, 73187995882144131, 144682639966650755, 72625045928722819, 146384649336160514, 145258749429317890, 145254351382806786, 73201155391389955, 145812903289716994, 145249953336295683, 73192359298367747, 216748961107575043, 72633773302268291, 146375818883399939, 145249918976557315, 73750877116088707, 216740165285101955, 72624977209246084, 292782664339997059, 363155841194459652, 145258852508532994, 145258818148794626, 73201224110866690, 146375956322353410, 145250056415510786, 145250056415510786, 73192462377582850, 145812937649455362, 145250022055772418, 73192428017844482, 216744666140279042, 72633876110934274, 146384649336160514, 145263147475828994, 145258749429317890, 73201155391389954, 146375853243138306, 145249953604731138, 73192359298367746]

/-- Packed weights, chunk 19. -/
def ms9C_W19 : List ℕ := [216744597420802306, 72633841753309571, 146375887334441218, 145249987427598594, 73750945298694531, 216740233467707779, 72625045660287363, 146384649067725058, 145263147207393538, 145258749160882434, 73764105076375810, 146375852974702850, 145249953067860226, 73759707031978371, 216748960841253251, 72633807125135747, 218433412652892418, 217870462701584771, 73755274625728899, 217303114701652355, 72624976674488836, 512373179033928324, 581061938432262789, 581035619409560325, 581602796149768965, 218464544995983747, 74349356920144387, 585504034664841989, 653625446065341189, 291067531697897859, 291067531429462403, 74894783675433475, 364813838157136259, 363125022925046147, 291067428618699267, 146952240811278851, 364250921758163459, 290504512490242563, 146389324682822148, 434056716250858115, 72629478869729538, 658181135324513029, 363155637183496579, 363142477672137091, 291084883365790211, 146969695558369795, 365376685299777923, 363124886022980099, 291067291718713859, 146952103642874500, 436308378896105987, 363129317626020356, 73192360103674114, 216744598226108674, 72629410150252802, 365394275875226115, 363151306516398595, 363701062598722052, 73201155928260866, 436871362403959300, 145249953873166594, 73192394194977026, 216744597957673218, 72629444241555714, 145808505509544193, 145249953873166594, 73750946101887234, 216740234270900482, 72625046463496578, 293345648655253891, 363155875554181507, 363142715774403075, 291089451065606659, 146974297349489156, 365376923402043907, 363125192309932547, 363692471858823684, 73192462377582850, 436875828364640772, 145250022055772418, 73196826064355586, 216744666140279042, 72633876110934274, 365961588712210947, 435776213657649668, 145258749429317890, 73764105344811266, 146375853243138306, 145249953338392834, 73192359300464898, 216744597420802306, 72633842021745026, 146375853243138306, 145249953336295682, 73750945833468290, 216740234002481538, 72625045926625666, 365398639291482755, 145263147742167298, 145258749695656194, 73764105611149570, 146375853509476610, 145249953602633986, 73759707564654978, 216748961373929858, 72633807659909506, 218433413187666178, 217870463234261378, 73755275160502658, 217303115236426114, 72624977207148931, 293345648917414403, 363160273594417667, 363142750129947139, 291089485687489028, 73201258468507906, 365376957757587971, 363125192572093060, 145250056413413634, 73192462375485698, 146375921960517890, 145254420100186370, 73196826062258434, 216749064184692994, 72633910468592002, 365965987020866052, 145263147473731842, 145821699380642050, 73764105342714114, 218433447278969090, 145249953602633986, 73759741924393346, 216749029824971138, 72633841749115266, 218433481370272002, 217870531416867202, 73755343609446786, 217303183685370242, 72625045656093059, 146389047112139010, 145263147205296386, 145821699112206594, 73768503120806274, 218433447010533634, 217874929463378306, 73759707027784066, 217311945150218626, 72633807120941443, 218996362604233090, 217870462697390466]

/-- Packed weights, chunk 20. -/
def ms9C_W20 : List ℕ := [73755274621534595, 217303114697458051, 72624976668197380, 1316966388191151495, 1380034513679369608, 508401779025723907, 508406040172249603, 436348479692947971, 146398120784216322, 74340527014723970, 511753090467185155, 508375460005102083, 508375288745378307, 218442555312881922, 218442555310784770, 74327367237026178, 512315732260897283, 290500012448727298, 290500046542127362, 218442452502102402, 74327264696779138, 292188895328649474, 290500045738918274, 218442451969425794, 74327263893586306, 363120589992411522, 72629444514185345, 74327298519663106, 289374146096333314, 72629478876020993, 512368267761893891, 508432016673423875, 290513103509045506, 290517501289218306, 218459907249193346, 74344719443870082, 292188759229776130, 290499909908480258, 290499909373706626, 218442315602116994, 74327127528374658, 292188758160228738, 290504340976746882, 218446747207270786, 73192360109965441, 363683402777428354, 145249954147893377, 73192360109965569, 144687004192375041, 72629410156544257, 292773697538801922, 290526295773725058, 581593585902797444, 219022890226483586, 74907702150627842, 656998093335675524, 290499942129140098, 73192359575191681, 73192359843627265, 145812903564443777, 145249953879457921, 73192359841530113, 144687003926036737, 72629409890205953, 364826928152117634, 145258749968285825, 145254351923871873, 73196757885944065, 145812903830782081, 145249953877360769, 73192359841530113, 144687003923939585, 72629409888108801, 364804938190095106, 363116088331928323, 73187961795019009, 144682605879525633, 72625011841597697, 512373176108401155, 290530967620206850, 290517808110944514, 290517705033826690, 218460145355637122, 74344957279797634, 292752015738585346, 290500250286735746, 291067495209550210, 219009935531377026, 73192462383874177, 657002695661568644, 290504442181124482, 73192393666494593, 73192428026233089, 145812937655746689, 145250022062063745, 73192428024135937, 144687072108642561, 72629478072811777, 292778094782103938, 363151237008376194, 291080448835125634, 73196757353267329, 73201155399778561, 364809300547273090, 145249953346781313, 145249953344684161, 73192359308853505, 145812903296008321, 145249953344684161, 73192359306756353, 144687003391262977, 72629409353335041, 146380251293843585, 145258749433512065, 145254351387000961, 73196757351170305, 145812903293911169, 145249953342587137, 73192359304659201, 144687003389165825, 72629409353335041, 145808505247400321, 145249953342587265, 73187961258148097, 144682605342654721, 72625045934997889, 292782664881062274, 290535297475740034, 145254454464118913, 145258818150891649, 73201224112963841, 145813006371029121, 145250056417607809, 145250022057869441, 73192462379680001, 145812937651552385, 145249987698131201, 73192428022038785, 144687037744709889, 72629478068617473, 146384649338257537, 145258749431414913, 145254351384903937, 73201155395584257, 145812903291814145, 145249953340506369, 73192359302578433, 144687003387068673, 72629409617592577, 145808505245303169]

/-- Packed weights, chunk 21. -/
def ms9C_W21 : List ℕ := [145249953340490113, 73750911477907841, 216740199646921089, 72625045932917122, 365394240986989314, 145258749431398785, 145254351384887681, 73201155395584385, 145812903291797889, 145249953340490113, 73192359570997633, 216748961111769473, 72633807666184578, 146375818887594369, 145249919249187201, 73755275166777730, 217303115242701186, 72624977213424002, 292215386668056834, 290530969216139522, 290517809704780162, 290517741522174338, 73196860958867585, 74349391548318210, 292752017332420994, 290500286506647938, 291067531964252546, 145250057220817025, 73192463182889217, 364813838423490946, 145249988767678593, 145250022861078657, 73192428823150849, 145812972546064513, 145250022592643201, 73192428823150849, 144687072639222017, 72629478869729537, 292782494957224322, 363155637449851266, 145254352454451329, 145258750234624129, 73201156196696321, 145812904361361537, 145249954410037377, 145249954410037377, 73192360372109569, 145812903826587777, 145249954141602049, 73192360103674113, 144687004188180737, 72629410418688257, 146384649604595841, 145258749697753217, 145254351651242241, 73201155928260865, 145812903558152449, 145249953873182977, 73192359835255041, 144687003919745281, 72629444241572097, 145808505511641473, 145249953873166721, 73750946101887361, 216740234270900609, 72625046465593730, 145826165878194305, 145263250555043969, 145258852508532865, 145258818148794497, 73201258470605057, 146375956322353281, 145250090775249025, 145250056415510785, 73192462377582849, 145812937649455361, 145250022055788801, 73192428017860865, 144687072102351105, 72633876110950657, 146384649336160385, 145263147475828993, 145258749429334273, 73201155391406337, 146375853243154689, 145249953336312065, 73759741928587521, 216744597420818817, 72633842021745025, 146375853243138433, 145249953336295809, 73750945835565441, 216740234004578689, 72625045928722818, 365398639027208963, 145263147475829121, 145258749429318017, 73764105344811393, 146375853243138433, 145249953336295809, 73759707568832897, 216748961378107777, 72633807661990274, 218433412921328001, 217870463238439297, 73755275162583426, 217303115238506882, 72624977209246082, 292782698970251778, 145263216195289345, 145258852508516609, 145258818148778241, 73201258470588673, 146375956322337025, 145250090775232769, 145250056415494401, 73192462377566465, 145812937649438977, 145250022055756033, 73196826066436481, 216744666142359937, 72633910472769922, 146384649336144129, 145263147475812609, 145258749429301505, 73764105346892161, 146375853243121921, 145249953606812033, 73759741928554881, 216749029829132673, 72633841753293186, 146375887336522113, 217870531421028737, 73755343613624706, 217303183689548162, 72625080022106626, 146389047114219777, 145263147207377153, 145821699116384641, 73768503124984194, 218433447014711681, 217874929467539841, 73759707031961986, 217311945154396546, 72638205173727746, 218996362608411010, 217870462701568386, 74318224581231106, 289360708741661186, 72624976674456066]

/-- Packed weights, chunk 22. -/
def ms9C_W22 : List ℕ := [292215421029859714, 290530969484542338, 290517844332921218, 290517741524238722, 290522173662052866, 73201259275895041, 292752051960562050, 290500286777147778, 145250057220800641, 145250057220800769, 73192463182872833, 364813838425539074, 145250023129497857, 145250022861062401, 73192429091569921, 145812972546048257, 145250022861062401, 73192428823134465, 144687072907641089, 72629478869713153, 292782494959288706, 145263148281118849, 145258750503043329, 145258750234607873, 73201156465115393, 146375854316863745, 145249954678456577, 145249954410021121, 73192360372093185, 145812904095006977, 145249954141585665, 73192360372093185, 144687004188164353, 72633842824921473, 146384649604579585, 145263147744248065, 145258749966172417, 73201155928244481, 146375853779992833, 145249953875247361, 73192394197057793, 216744632317395329, 72633842558583170, 146375853779992961, 145249988232888705, 73755344416817538, 217303184492740994, 72625046463463810, 293350081329906178, 145263250555027713, 145258852508516609, 145258852508516609, 73201258470588673, 146375956322337025, 145250090775232769, 145250056415494401, 73192496737304833, 146375921962598657, 145250022057853185, 73196826066436353, 216749064186773889, 72633910741188994, 146389047382655233, 145263147475812609, 145258749431398657, 73764105346892033, 146375853245219073, 217874930004410625, 73759741928554881, 216749030097568129, 72633842021712258, 218433447281049985, 217870531955802497, 73755343879946626, 217303183955870082, 72625045928690050, 146389047380558081, 145263147473715457, 145821699649061249, 73768503659741570, 218433447547388289, 217874930000216449, 73759707566719362, 217311945689153922, 72638205974823426, 218996363143168386, 217870463236325762, 74318225382326786, 289360709542756866, 72624977475551746, 146389150459773185, 145263250552930561, 145258886866157825, 145258852506419457, 73201258468491521, 146375990679978241, 145250090773135617, 145250090773135617, 73759844735140225, 146375921960501505, 145254420368605441, 73759810643837314, 217312048497836418, 72633910468559234, 146389047380558081, 145267545520226561, 145821699649061121, 73768538017382786, 218433447547388161, 217874930000216449, 73759741924360578, 217311979778359682, 72633842017517954, 218996431592112514, 217870531685269890, 74318327922573826, 289360812083003906, 72625080015798786, 146389047112122625, 217888089243140481, 217883725556367746, 73768503120773506, 219000829370188162, 217874929463345538, 73759741387489666, 289373937234625026, 72638205167419906, 218996362604200322, 217874860743868802, 74318224574923266, 289360708735353346, 145249953336296067, 365416716303532417, 363169349166629249, 1162067088371188996, 1234128669220947204, 435772197632705025, 217888297836478721, 145830703800647937, 370013820689286789, 1170445366974842116, 1234626197964064004, 435750208742326785, 217875138060878081, 217875138327216385, 145817544289288449, 147519900504818306, 438564786710741505, 217875035786969345, 217875035252195585]

/-- Packed weights, chunk 23. -/
def ms9C_W23 : List ℕ := [217875035248017665, 145817441480622337, 148087077245043330, 219563884307153153, 217875034717438209, 217875034713260289, 145817440677413121, 73759881267659137, 219000934615908609, 435754502094930562, 364255459966009986, 73759881263481217, 581554141986570882, 217875069341434241, 73759881265578369, 217316517434507649, 72638379673682305, 1171143214343275780, 435793845610054145, 217888126847287553, 217888126312513793, 217888126308335873, 145830532540940545, 148113259365679746, 219563782568018177, 217874932978286849, 217874932443529473, 217874932439351553, 145817338403504385, 73759744634012033, 219563781498487041, 217874931640320257, 217874931904577793, 364259652135092866, 74327126190489985, 511189589694956162, 508374840200512130, 218442314262167937, 74327126454747521, 291058425847234945, 217879364310827393, 73764176503406977, 217316414623744385, 72638276596580737, 219585770923622657, 217901319111983361, 217888124974547201, 217892523285315841, 364286038535111298, 74340319524716929, 219563780695277825, 508374838340289154, 508374838602465922, 218442313463153025, 74327125387297153, 583247182394917506, 290499907494805889, 218442313458975105, 74327125651554689, 291062857450291585, 217879363505537409, 73764175700214145, 217316413822648705, 72638275793388033, 220148721135026433, 508423217088922242, 290513101628047745, 218455507592216961, 74340319784796545, 292188757348778369, 290499907490644353, 218442313452700033, 74327125647376769, 291062857444016513, 217879363769811329, 73764175693955585, 217316413816373761, 72629409619722497, 292201951490343297, 290517499676606849, 218451109547770241, 74898871693771265, 291621409353007489, 290499907761127937, 74327125649457665, 289374008124817921, 72629409888157953, 291621409621442945, 290495509983035905, 73187961795068161, 144682605879574785, 72625011841646849, 438609071313224193, 217901558820634881, 217888399042937089, 217888330325573889, 217888330321395969, 145830736285548801, 73777574653870465, 219564054763667713, 217875239265255681, 217875136188137729, 217875170543698177, 364260095322030722, 74327330738307457, 219563882969186561, 508375042888106626, 508375077241586306, 218442415737061761, 74327227661205889, 583247421034037890, 290500009768714625, 218442415732883841, 74327262016766337, 291062959724200321, 217879465779446145, 73764312065425793, 217316550187860353, 72638412158599681, 219590168166940929, 217901318308774145, 508401225008743042, 508405623048995458, 218455506797379969, 74340318721524097, 511752536450204290, 508374836733903490, 290499906695790977, 218442312659960193, 74327124586201473, 292188756549763457, 290499906691613057, 218442312655782273, 74327124579926401, 291062856647098753, 217879362702344577, 73764174628585985, 217316412751020545, 72629409353384193, 512359466839409282, 290521896915763585, 290513100824854913, 218455506789024129, 74340318713168257, 292188756545585537, 290499906687451521, 218442312649523585, 74327124575764993, 291625806594244993, 290499906689532417]

/-- Packed weights, chunk 24. -/
def ms9C_W24 : List ℕ := [74331557250433537, 72629409351287041, 72629409351303425, 292201950687150465, 290517498873414017, 290508702782505473, 74898870622142977, 291625806596325889, 290499906689516033, 74327159206003201, 144687003389214977, 72629409351287041, 291621443177972225, 290495543273243137, 73187961258197249, 144682605342703873, 72625011306889473, 219590408666251521, 508428094282220162, 508406173037593218, 290513272617238913, 218455712939049345, 74344922909704577, 512316036385964674, 290500181556920705, 290500112837460353, 218442553159270785, 74327365083414913, 292188859618509185, 290500009758278017, 218442450082185601, 74327262006329857, 291625944026907009, 290500044120097281, 74331660321260033, 289378542528184833, 72629478068683009, 292210746771833217, 290526294958096769, 290513100818596225, 218459904829276545, 74344716753420801, 292188756539326849, 290499906681192833, 290499906681176577, 74894507197612545, 363683400625914241, 290499906681176577, 73192359302627585, 144687003387134209, 72629409349222657, 292769298680807809, 290521896913650049, 291076050774082049, 74903303290569217, 364246350579319297, 290499941042979329, 73192359302627585, 144687003387117825, 72629409349206273, 364241987163062785, 290495543264887298, 73187961256116481, 144682605340623105, 72625011302695169, 292215282257215873, 290530864803201409, 290517705025520001, 290517670665798145, 74912236822479361, 292751912653160833, 290500181558968705, 291067460839440897, 74894678996189697, 364250851704996353, 290504442168656385, 73192393662333185, 144687037746839809, 72629443708928257, 292773696727302657, 363146838951494145, 291080448822657537, 73196757349105921, 364809300534804993, 363124883080807041, 73192359302611201, 144687003387117825, 72629409349189889, 364241952805388802, 290499906953724546, 73187961256100097, 144682605340606721, 72625011304792321, 292769264321036673, 363146839222010369, 145254351387033857, 146965261017334274, 145812903293944065, 145249953340522753, 73192359302611201, 144686969027379457, 72629374989451521, 364809232085860866, 145249918980800769, 73187926896361729, 144682570980868353, 72624977213489409, 219586012494561537, 217901595308982529, 217888401169465601, 217888332718440705, 436344046991262338, 363723503270445698, 73777576780398977, 219564056890196225, 217875241658122497, 217875173207081217, 508375287648862850, 218442520940691841, 74327367224574337, 220126869941551361, 508375083101028994, 290500011899421057, 218442418129928577, 74327264413811073, 292188860954378625, 290500011362582913, 218442417324638593, 74327263876956545, 291062961315955073, 217879501999391105, 73764313923535361, 217316552045953537, 72629444510040321, 219590170559807745, 217905719014490369, 508405628908438146, 290513102959739265, 218455509190246785, 74344719160902017, 512315492256809602, 290499909625512321, 290499909088657793, 218442315319165313, 74327127243309441, 292188758143615361, 290499908551819649, 218442314513891713, 74327126706471425, 291625808458613121]

/-- Packed weights, chunk 25. -/
def ms9C_W25 : List ℕ := [290499908820238849, 74331559114801665, 72629410150301953, 72629410150318337, 292210747570848129, 290526295757111681, 290513101617611137, 218459905894629761, 74344717818774017, 292188757338341761, 290499907746546049, 290499907746529793, 74894508262965761, 363683401691267457, 290499907746529793, 73192359835304193, 144687003919810817, 72629409881899265, 292769299746161025, 290521897979003265, 291076051839435265, 74903304355922433, 364246351644672513, 290499908017029633, 73192359835304193, 144687003919794433, 72629409881882881, 364241988228416001, 290495544330240514, 73187961788793089, 144682605873299713, 72625011835371777, 511805793721729666, 508432561037755010, 290513375690162561, 290513306970718593, 218455712932774273, 74344957263167873, 292189031410893185, 290500215910384001, 290500147190940033, 218442553153012097, 74327399436894721, 292188859612250497, 290500044111757697, 290500044111741441, 74894644628177409, 363683538056479105, 290500044111741441, 73192428017910017, 144687072102416641, 72629478064505089, 292215144812085633, 290530692998349185, 290517498858848641, 290517498858832385, 74912099375268353, 292751706486489473, 290499906672836993, 291067289303024129, 73192359298449665, 364250783247761921, 290504339349586433, 73192359298449665, 144687003382956289, 72629409345028353, 292773696718963073, 363146873573425665, 291080483442491905, 73196757344944385, 364809335154639361, 363124883340919425, 73192359298433281, 144687003382939905, 72629409345028353, 364241987154690562, 363120485294375554, 73187961251922177, 144682605336428801, 72625011298517249, 292215316610679169, 290530899156664705, 290517739376886145, 290517705287696897, 74912271173845505, 292751947004526977, 363125158218727937, 291067495461339649, 73192428017877249, 364813836280316417, 363124986420068993, 73192393658155265, 144687037742661889, 72629478064472321, 292778095035974145, 363151237260165633, 363138077480387201, 73196757344928001, 364813733201117825, 363124883340870273, 73192359298433281, 144687003382923521, 72629409345012097, 364804937378628226, 145249953336344833, 73187961251922177, 144682605336428801, 72625011569033601, 365394240980812289, 145258749429350657, 145254351382839553, 73201155391439105, 145812903289749761, 145249953336344833, 73192359298416897, 144686969023185153, 72633773302317313, 146375818883449089, 145249918976606465, 73750877116137729, 216740165285150977, 72624977209311617, 439748237000327810, 217906027180409217, 290513411660398977, 290513308849619329, 218455748903010689, 74344958875763201, 292189067381129601, 290500252149039489, 290500149338276225, 290500183429579265, 74327401317892609, 292751846072746369, 290500046798029185, 290500046529610241, 74894646775497217, 364246489622495745, 290500080352494081, 73192428554731777, 144687072639238401, 72629478869745921, 292215146690986369, 290530695145685377, 290517501545120129, 290517501276701185, 74912101522588161, 292751709172760961, 363124886293561857, 291067291718779393]

/-- Packed weights, chunk 26. -/
def ms9C_W26 : List ℕ := [73192360372125953, 364813734811664897, 363124885219836545, 73192360103690497, 144687004188197121, 72629410150285569, 292778129932534273, 363151272425161217, 363138078285628033, 73196757613330689, 364813734006358657, 363124884414546561, 73192359835271425, 144687003919778049, 72629409881850241, 145808505511657729, 145249953873199361, 73187961788760321, 144682605873266945, 72625046197174657, 292219748748460417, 290535331562881537, 290517808098427393, 290522137425478145, 73201224110883073, 292752015726068225, 363125192309998081, 363125123858956929, 73192462377599233, 364813836280267393, 363125020779758209, 73192428017877249, 144687072102383873, 72629478064456065, 293345442767438337, 363155669666366081, 363142475526849153, 73201155391422721, 365376683154489985, 435749860006855425, 73192359298400641, 144687003382907265, 72633842021777793, 364809335156654850, 145249953338425601, 73187961253986689, 144682605338493313, 72625045928755585, 146384649336176897, 145258749429334273, 145254351382823169, 73201155391422721, 145812903289733377, 145249953336328449, 73192359300497665, 216748961109704961, 72633807662039425, 146375818883432705, 145249918978687233, 73755275162632577, 217303115238556033, 72624977209295233, 292782698701881729, 363155841194492289, 363142715776549249, 291089451065655682, 146974297349554690, 365376923404190081, 363125157950243202, 363692471858889090, 73192462377615617, 145812937649471617, 363129419094688258, 73192428017877249, 216744666140311809, 72633876113064193, 365961588712259970, 435776213657715074, 363705425748689410, 73201155391422721, 437434277460836866, 145249953604763905, 73192359300497665, 216744597422932225, 72633841753342209, 146375887334473985, 145249987429728513, 73755343613673729, 217303183689597185, 72625045660320001, 365965986221916674, 145263147207426305, 145258749160915201, 73764105078505729, 146375852974735617, 145249953069990145, 73759707032011009, 217311945154445569, 72633807125168385, 218433412655022337, 217870462701617409, 73755274625761537, 217303114701684993, 72624976674521473, 219586012773384449, 217901595319369985, 217888435810107649, 217888332999328001, 507838691375399554, 217892765139255681, 73777577063399809, 219564091530838273, 217875241939009793, 508375289018008194, 290500114993168769, 218442521221579137, 74327367505461633, 511752748220367490, 290500012719260033, 290500012184486273, 218442418144461185, 74327264696779137, 292188861239443841, 290500011381277057, 218442451971522945, 74327263895667201, 291625911550263681, 290500046005273089, 74327264162021889, 289374180726604289, 72629478876020993, 219590170840695041, 508432016946053762, 290513103779578241, 290513103244804481, 218455509204779393, 74344719443870081, 292188759500308865, 290499909910577537, 290499909375803777, 218442315335778689, 74327127528358401, 292188758430761345, 290499908574691713, 290499908841046529, 74894509086933505, 291625808741597697, 290499908838949377, 74331559399850497, 144687004194472193]

/-- Packed weights, chunk 27. -/
def ms9C_W27 : List ℕ := [72629410156544257, 292215145633988993, 290530693822333313, 290517499955429761, 290517499953349121, 74907702152724993, 292751707583070593, 290499907771499009, 290499907771499009, 73192359843627265, 364246351663399425, 290504306082251265, 73192359843627265, 144687003926036737, 72629409890205953, 292773697803059713, 363146840029331969, 291080450168914433, 73196757885944065, 364809301881061889, 363124850069422721, 73192359841530113, 144687003926036737, 72629409888108801, 364241988507206146, 290499942657622658, 73187961795019009, 144682605879525633, 72625012112130305, 439748234343170690, 290526569844228481, 290513410066530689, 290513306989412737, 218460145357734273, 74344957281878529, 292189065787261313, 290500250288832897, 290500147213812097, 290500181571469825, 74894747726053889, 292751843948282241, 290500044136710657, 290500044136710657, 73192428026233089, 364246488028611073, 290500078760690177, 73192428026233089, 144687072108642561, 72629478072811777, 292215144830779777, 290530693021221249, 290517498883801601, 290517498883801601, 73201155399778561, 292751706511442433, 363124883367985665, 291067289327960577, 73192359308853505, 364813733219860993, 363124883363807873, 73192359306756353, 144687003391262977, 72629409355432193, 292778129406099969, 363151271632372225, 363138077494952577, 73196757351170305, 364813733215683201, 363124883357516417, 73192359306756353, 144687003389165825, 72629409353335169, 364804971750834818, 145249953342587137, 73187961260245249, 144682605344751873, 72625045934997889, 292219749021041025, 290535331567043073, 290517808371008001, 290522137700139521, 73201224112963841, 292752015998648833, 363125192584659457, 363125123865199233, 73192462379680001, 364813836286509697, 363125020788081281, 73192428022038785, 144687072106545409, 72629478068617601, 293345443042099713, 363155669672608385, 363142475535172225, 73201155395584257, 365376683162813057, 435749859748840193, 73192359302562177, 144687003387068801, 72633842025939329, 364809335431316226, 145249953608925441, 73187961524486529, 144682605608993153, 72625045932917121, 146384649338257665, 145258749431415041, 145254351384903937, 73201155395584257, 145812903291814145, 145249953340489985, 73192359570997505, 216748961380204801, 72633807666200961, 146375818887594241, 145249919249187073, 73755275166794113, 217303115242717569, 72624977215537537, 220157827260400001, 290526605797802369, 290513411926704513, 290517741790609793, 290517741255852545, 74344993770242561, 292189067647435137, 290500252415345025, 290500184234852865, 290500183966417409, 74894784212304385, 292751846609584641, 290500047332770305, 291063031109059073, 73192429091586305, 364809474201944577, 363120624612229761, 73192428823150849, 144687072907657473, 72629478869729537, 292782495225659777, 290535093729034753, 290517502079861249, 290521933949239809, 73201156465131777, 292751709707502081, 363124886559851009, 363124886293529217, 73192360372109569, 364813735080051329, 363124885488222849]

/-- Packed weights, chunk 28. -/
def ms9C_W28 : List ℕ := [73192360372109569, 144687004188180737, 72629410418688385, 293345478198755841, 363155670471623297, 363142476600525441, 73201155928260865, 365376684228166273, 435749826722890497, 73192359835238785, 144687003919745409, 72633842558615937, 364809370587972354, 145249988232904961, 73187996148466049, 144682640232972673, 72625046465593729, 292782733330022913, 290535400282325505, 362579834540458497, 362579766091530881, 73201258470605057, 293319398083592705, 363125261297861249, 363125158218646145, 73192496737321217, 365376820593377921, 435745599401329409, 73192428017844609, 144687072102351233, 72633910741221761, 293349875442074241, 363160067712828033, 435204502241510145, 73201155391390081, 365944065784644353, 145249953336295809, 73759741928587649, 144691436059672961, 72633842021745025, 146375853243138433, 145249953336295809, 73750945835565441, 216740234004578689, 72625045928722945, 146384649336160513, 145263147475828993, 145258749429317889, 73764105344811265, 146375853243138305, 145249953336295681, 73759707568849281, 216748961378124161, 72633807662006657, 218433412921327873, 217870463238455681, 73755275162599809, 217303115238523265, 72624977479795201, 293345648923705729, 363160273600708993, 363142750134141314, 291089485691683330, 73201258470605057, 365376957761782146, 363125192578384386, 145250056415510785, 73192462377582849, 146375921962615041, 145254420102283521, 73196826064355585, 216749064186790145, 72633910472786177, 365965987025060354, 145263147475828993, 145821699382739201, 73764105344811265, 218433447281066241, 145249953604731137, 73759741928587521, 216749029829165313, 72633841753309441, 218433481372369153, 217870531421061377, 73755343613640961, 217303183689564417, 72625045660287361, 146389047114236161, 145263147207393537, 145821699114303745, 73768503125000449, 218433447012630785, 217874929467572481, 73759707031978241, 217311945154412801, 72633807125135745, 218996362608427265, 217870462701584641, 73755274625728897, 217303114701652353, 72624976674488833, 292215421029892353, 290530969484574977, 290517844332953857, 290517741524271361, 290522173662101761, 73201259275911297, 292752051960594689, 290500286777180417, 145250057220800641, 145250057220817025, 73192463182889089, 364813838425587969, 145250023129514113, 145250022861078657, 73192429091586177, 145812972546064513, 145250022861078657, 73192428823150721, 144687072907657345, 72629478869729409, 292782494959321345, 145263148281118849, 145258750503059585, 145258750234624129, 73201156465131649, 146375854316880001, 145249954678472833, 145249954410037377, 73192360372109441, 145812904095023233, 145249954141601921, 73192360372109441, 144687004188180609, 72633842824953985, 146384649604595841, 145263147744264321, 145258749966188673, 73201155928260737, 146375853780009089, 145249953875263617, 73192394197074049, 216744632317427841, 72633842558615809, 146375853780025473, 145249988232921217, 73755344416850177, 217303184492773633, 72625046463496449, 293350081329955073]

/-- Packed weights, chunk 29. -/
def ms9C_W29 : List ℕ := [145263250555043969, 145258852508532865, 145258852508532865, 73201258470604929, 146375956322353281, 145250090775249025, 145250056415510657, 73192496737321089, 146375921962614913, 145250022057869441, 73196826066452609, 216749064186806401, 72633910741221633, 146389047382671489, 145263147475828865, 145258749431414913, 73764105346908289, 146375853245235329, 217874930004426881, 73759741928587393, 216749030097600641, 72633842021744897, 218433447281082497, 217870531955835009, 73755343879979265, 217303183955902721, 72625045928722689, 146389047380574337, 145263147473731713, 145821699649093761, 73768503659774209, 218433447547420801, 217874930000248961, 73759707566752001, 217311945689186561, 72638205974872321, 218996363143201025, 217870463236358401, 74318225382375681, 289360709542805761, 72624977475600641, 146389150459789441, 145263250552946817, 145258886866174081, 145258852506435713, 73201258468507777, 146375990679994497, 145250090773151873, 145250090773151873, 73759844735172737, 146375921960517761, 145254420368621697, 73759810643869953, 217312048497869057, 72633910468591873, 146389047380574337, 145267545520242817, 145821699649077377, 73768538017415425, 218433447547404417, 217874930000248961, 73759741924393217, 217311979778392321, 72633842017550593, 218996431592145153, 217870531685302529, 74318327922622721, 289360812083052801, 72625080015847681, 146389047112138881, 217888089243172993, 217883725556400385, 73768503120806145, 219000829370220801, 217874929463378177, 73759741387522305, 289373937234673921, 72638205167468801, 218996362604232961, 217874860743901441, 74318224574972161, 289360708735402241, 145249953336344962, 1244908863954829957, 435803190907191554, 508401813655994626, 217892765405593729, 217892764870819969, 217892765139255425, 74340561376559233, 511753125097455874, 217875276298764417, 290500115527942273, 290500149352906881, 218442555581317249, 74327367507558529, 292188862308991105, 290500012719259777, 290500046544224385, 218442452772634753, 74327264698892417, 292188895599181953, 290500046009450625, 218442451971539073, 73192394469703809, 363683539947946113, 290500046275805313, 73192428829442177, 144687072913948801, 72629478876020865, 220157518840643713, 290526297648578689, 290513103779577985, 290517501291315329, 218459907519725697, 74344719445983361, 292188759500308609, 290499910179012737, 290499909375803521, 218442315604230273, 73192360378400897, 292188758430761089, 290499908843143297, 291067291200716929, 73192360112062593, 363683402779525249, 290504341513633921, 73192360109965441, 144687004194472065, 72629410427076737, 292778095587410049, 290530693822333057, 290517499955445889, 291080484266508417, 73201155936649345, 292751707583086721, 363124884439629953, 145249953881555073, 73192359845724289, 364250784338083969, 145249953881555073, 73192359843627137, 144687003928133761, 72629409890205825, 365394276422582401, 363146874657505409, 145254351923871873, 73196757888041089, 145812903830782081, 145249953879457921]

/-- Packed weights, chunk 30. -/
def ms9C_W30 : List ℕ := [73192359841529985, 144687003926036609, 72629410158641281, 364809336509235458, 145249953879457921, 73187961795018881, 144682605879525505, 72625046471868545, 220157791036293249, 290530967890739329, 290517808113041537, 290517739395661953, 218460145357750401, 73196860430385281, 292752015740682369, 290500250288832641, 290500181573566593, 291067529839837313, 73192462385971329, 292751843948298369, 363125020804841601, 145250022064160897, 73192428028330113, 364250920703295617, 145250022064160897, 73192428026232961, 144687072110739585, 72629478072811649, 292782492830711937, 290535091067748481, 363142475551932545, 145258749437706369, 73201155401875585, 365376683179573377, 145249953346781313, 145249953346781313, 73192359308853377, 145812903298105473, 145249953344684161, 73192359308853377, 144687003391262849, 72629409355432065, 365398673397448833, 145258749433512065, 145254351389098113, 73201155397681281, 145812903296008321, 145249953344684161, 73192359306772609, 144687003391262849, 72629443981525121, 146375853249429633, 145249953342587009, 73750945841840257, 216740234010853505, 72625045937111169, 292782699242913921, 290535331835478145, 363142750408867969, 145258818150891649, 73201258472702081, 365376958036508801, 145250090777346177, 145250056417607809, 73192462381777025, 145812937651552385, 145250022059966593, 73192428022055041, 144687072106545281, 72633876383580289, 146384649338257537, 145263147477926017, 145258749433512065, 73201155395600513, 146375853247332481, 145249953340506241, 73759741932781697, 144687003655520385, 72633842025939073, 146375853247332481, 145249953608925313, 73755343886270593, 217303183962194049, 72625045935014017, 365965987033448706, 145263147480023169, 145258749433512065, 73764105617440897, 146375853247332481, 145249953608925313, 73759707573026945, 217311945695461505, 72633807666184321, 218433413193957505, 217870463242633345, 73755275166777473, 217303115242700929, 72624977483972737, 220157827260399745, 290531003844313217, 290517844332953729, 290517741790625921, 290517775884025985, 73201259275911297, 292752051960594561, 290500286775099521, 363125126272712833, 291067566326087809, 73192463182889089, 364813838694023297, 145250023129514113, 145250023129514113, 73192429091586177, 145812972546064513, 145250022861078657, 73192428823150721, 144687072907657345, 72629513497903233, 292782495225675905, 363155672080121985, 145258750503059585, 145258750503059585, 73201156465131649, 146375854316880001, 145249954678472833, 145249954410037377, 73192360640544897, 145812904095023233, 145249954410037377, 73192360372125825, 144687004456616065, 72633842824953985, 146384649604595841, 145263147744264321, 145258749966188673, 73201155928277121, 146375853780009089, 145249953873182849, 73759742465458305, 144687038279499905, 72633842558615681, 146375853780009089, 145249988232904833, 73755344418947201, 217303184494870657, 72625046734028929, 292787165736272001, 363160342320185473, 145258886868271233, 145258852508532865]

/-- Packed weights, chunk 31. -/
def ms9C_W31 : List ℕ := [73201258470604929, 146375990682091649, 145250090775249025, 145250090775249025, 73192496737337473, 146375921962614913, 145250022055788673, 73759810648064129, 144691470148878465, 72633910741221505, 146389047382671489, 145267545522339969, 145258749429334145, 73768538021609601, 146375853243154561, 217874930004443265, 73759741928587393, 216749030097600641, 72633842021761153, 218433447281066113, 217870531957932161, 73755343882076289, 217303183957999745, 72625080559009921, 146389047382671489, 145263147475828865, 145821699382739073, 73768503661854849, 218433447281066113, 217874930004426881, 73759707568832641, 217311945691267201, 72633807662006401, 218996363145281665, 217870463238439041, 73755275162599553, 217303115238523009, 72624977479794817, 146389150461870209, 145263250555027585, 145258886868254849, 145258852508516481, 73201258470588545, 146375990682075265, 145250090775232641, 145250090775232641, 73759844739334273, 146375921962598529, 145254420370702465, 73759810648047745, 217312048502046849, 72633910472769665, 146389047382655105, 145267545522323585, 145821699651158145, 73768538021593217, 218433447549485185, 217874930004410497, 73759741928571009, 217311979782570113, 72633842021728385, 218996431596322945, 217870531689480321, 74318327928881281, 289360812089311361, 72625080022106241, 146389047114219649, 217888089247334529, 217883725560578177, 73768503124983937, 219000829374398593, 217874929467555969, 73759741391700097, 289373937240932481, 72638205173727361, 218996362608410753, 217874860748079233, 74318224581230721, 289360708741660801, 145249953342603522, 292219819344806017, 290531004112715905, 290517844603453569, 145254455267311745, 145258853313822849, 73201259275894913, 292752052231094401, 145250091580539009, 145250057489236097, 145250057220800641, 73192497811046529, 146375923036340353, 145250023397933185, 145250023129497729, 73192429091569793, 145812972814483585, 145250022861062273, 73192463451308161, 144687072907640961, 72633911544397953, 145826098234540161, 145263148549554305, 145258750771478657, 145258750503043201, 73201156465115265, 146375854585299073, 145249954678456449, 145249954678456449, 73192360640528513, 146375854048428161, 145249954412118145, 73196792780439681, 216749030900777089, 72633843095453825, 146389047651090561, 145263148012683393, 145258749968269441, 73764140243501185, 146375853782089857, 217874930541281409, 73759742465425537, 217311980587860097, 72633842827018369, 218433482177659009, 217870532492673153, 73755344416817281, 217303184492740737, 72625081093734529, 146389150461870209, 145263250555027585, 145258886868254849, 145258852508516481, 73205690876838017, 146375990682075265, 145250125134971009, 145250090777329793, 73759844739334273, 146375921964695681, 217874998723887233, 73759810648031361, 217312048770465921, 72633945100927105, 146389047382655105, 145267545524420737, 217883726097432705, 73768538021576833, 219000829911253121, 217874930004410497, 73759741930651777, 217311980050989185]

/-- Packed weights, chunk 32. -/
def ms9C_W32 : List ℕ := [72638274698494081, 218996431862644865, 217870531955802241, 73755343882043521, 217303183957966977, 72625080558960769, 146389047380557953, 217888089780011137, 217883726095335553, 73768503659741313, 219000829909155969, 217874930002313345, 73759741926457473, 289373938042028161, 72638205974823041, 218996363143168129, 217874861282836609, 74318225382326401, 289360709542756481, 145249954143699202, 146389150459773057, 145267682959179905, 145258886866157697, 145263284912668801, 73768640828162177, 146375990679978113, 145250125132873857, 145817439041503361, 73759879363313793, 218437914313375873, 217874998719692929, 73759845003575425, 217312048497836161, 72638343143243905, 146956395380490369, 217888089780011137, 217883726093238401, 73772936063893633, 219000829907058817, 217874930268651649, 74327124552466561, 217311980046794881, 72638274692202625, 218996431592112257, 217874929731780737, 74318327922573441, 289360812083003521, 145250056683946242, 219013989149982849, 217892521649389697, 217888123602878593, 74335885480444033, 219563779323609217, 290499905860944001, 74327123747160193, 289373937234624641, 145263181835567362, 291621304642060417, 290499802781728897, 146943201243070722, 361985685403500802, 145249953336295682]

theorem ms9C_chunk0 : ms9C_allOK ((ms9C_G 0).take 150) ms9C_W0 = true := by decide +kernel

theorem ms9C_chunk1 : ms9C_allOK ((ms9C_G 1).take 150) ms9C_W1 = true := by decide +kernel

theorem ms9C_chunk2 : ms9C_allOK ((ms9C_G 2).take 150) ms9C_W2 = true := by decide +kernel

theorem ms9C_chunk3 : ms9C_allOK ((ms9C_G 3).take 150) ms9C_W3 = true := by decide +kernel

theorem ms9C_chunk4 : ms9C_allOK ((ms9C_G 4).take 150) ms9C_W4 = true := by decide +kernel

theorem ms9C_chunk5 : ms9C_allOK ((ms9C_G 5).take 150) ms9C_W5 = true := by decide +kernel

theorem ms9C_chunk6 : ms9C_allOK ((ms9C_G 6).take 150) ms9C_W6 = true := by decide +kernel

theorem ms9C_chunk7 : ms9C_allOK ((ms9C_G 7).take 150) ms9C_W7 = true := by decide +kernel

theorem ms9C_chunk8 : ms9C_allOK ((ms9C_G 8).take 150) ms9C_W8 = true := by decide +kernel

theorem ms9C_chunk9 : ms9C_allOK ((ms9C_G 9).take 150) ms9C_W9 = true := by decide +kernel

theorem ms9C_chunk10 : ms9C_allOK ((ms9C_G 10).take 150) ms9C_W10 = true := by decide +kernel

theorem ms9C_chunk11 : ms9C_allOK ((ms9C_G 11).take 150) ms9C_W11 = true := by decide +kernel

theorem ms9C_chunk12 : ms9C_allOK ((ms9C_G 12).take 150) ms9C_W12 = true := by decide +kernel

theorem ms9C_chunk13 : ms9C_allOK ((ms9C_G 13).take 150) ms9C_W13 = true := by decide +kernel

theorem ms9C_chunk14 : ms9C_allOK ((ms9C_G 14).take 150) ms9C_W14 = true := by decide +kernel

theorem ms9C_chunk15 : ms9C_allOK ((ms9C_G 15).take 150) ms9C_W15 = true := by decide +kernel

theorem ms9C_chunk16 : ms9C_allOK ((ms9C_G 16).take 150) ms9C_W16 = true := by decide +kernel

theorem ms9C_chunk17 : ms9C_allOK ((ms9C_G 17).take 150) ms9C_W17 = true := by decide +kernel

theorem ms9C_chunk18 : ms9C_allOK ((ms9C_G 18).take 150) ms9C_W18 = true := by decide +kernel

theorem ms9C_chunk19 : ms9C_allOK ((ms9C_G 19).take 150) ms9C_W19 = true := by decide +kernel

theorem ms9C_chunk20 : ms9C_allOK ((ms9C_G 20).take 150) ms9C_W20 = true := by decide +kernel

theorem ms9C_chunk21 : ms9C_allOK ((ms9C_G 21).take 150) ms9C_W21 = true := by decide +kernel

theorem ms9C_chunk22 : ms9C_allOK ((ms9C_G 22).take 150) ms9C_W22 = true := by decide +kernel

theorem ms9C_chunk23 : ms9C_allOK ((ms9C_G 23).take 150) ms9C_W23 = true := by decide +kernel

theorem ms9C_chunk24 : ms9C_allOK ((ms9C_G 24).take 150) ms9C_W24 = true := by decide +kernel

theorem ms9C_chunk25 : ms9C_allOK ((ms9C_G 25).take 150) ms9C_W25 = true := by decide +kernel

theorem ms9C_chunk26 : ms9C_allOK ((ms9C_G 26).take 150) ms9C_W26 = true := by decide +kernel

theorem ms9C_chunk27 : ms9C_allOK ((ms9C_G 27).take 150) ms9C_W27 = true := by decide +kernel

theorem ms9C_chunk28 : ms9C_allOK ((ms9C_G 28).take 150) ms9C_W28 = true := by decide +kernel

theorem ms9C_chunk29 : ms9C_allOK ((ms9C_G 29).take 150) ms9C_W29 = true := by decide +kernel

theorem ms9C_chunk30 : ms9C_allOK ((ms9C_G 30).take 150) ms9C_W30 = true := by decide +kernel

theorem ms9C_chunk31 : ms9C_allOK ((ms9C_G 31).take 150) ms9C_W31 = true := by decide +kernel

theorem ms9C_chunk32 : ms9C_allOK ((ms9C_G 32).take 150) ms9C_W32 = true := by decide +kernel

theorem ms9C_G_end : ms9C_G 33 = [] := by decide +kernel

theorem ms9C_step (k : ℕ) (W : List ℕ) (h1 : ms9C_allOK ((ms9C_G k).take 150) W = true)
    (h2 : ∀ p ∈ ms9C_G (k + 1), ∃ y, ms9C_check p y = true) :
    ∀ p ∈ ms9C_G k, ∃ y, ms9C_check p y = true := by
  intro p hp
  rw [← List.take_append_drop 150 (ms9C_G k), List.mem_append] at hp
  rcases hp with hp | hp
  · exact ms9C_allOK_mem _ _ h1 p hp
  · exact h2 p hp

theorem ms9C_gen_ok : ∀ p ∈ gen 9, ∃ y, ms9C_check p y = true := by
  have h33 : ∀ p ∈ ms9C_G 33, ∃ y, ms9C_check p y = true := by
    rw [ms9C_G_end]
    intro p hp
    simp at hp
  have h32 := ms9C_step 32 ms9C_W32 ms9C_chunk32 h33
  have h31 := ms9C_step 31 ms9C_W31 ms9C_chunk31 h32
  have h30 := ms9C_step 30 ms9C_W30 ms9C_chunk30 h31
  have h29 := ms9C_step 29 ms9C_W29 ms9C_chunk29 h30
  have h28 := ms9C_step 28 ms9C_W28 ms9C_chunk28 h29
  have h27 := ms9C_step 27 ms9C_W27 ms9C_chunk27 h28
  have h26 := ms9C_step 26 ms9C_W26 ms9C_chunk26 h27
  have h25 := ms9C_step 25 ms9C_W25 ms9C_chunk25 h26
  have h24 := ms9C_step 24 ms9C_W24 ms9C_chunk24 h25
  have h23 := ms9C_step 23 ms9C_W23 ms9C_chunk23 h24
  have h22 := ms9C_step 22 ms9C_W22 ms9C_chunk22 h23
  have h21 := ms9C_step 21 ms9C_W21 ms9C_chunk21 h22
  have h20 := ms9C_step 20 ms9C_W20 ms9C_chunk20 h21
  have h19 := ms9C_step 19 ms9C_W19 ms9C_chunk19 h20
  have h18 := ms9C_step 18 ms9C_W18 ms9C_chunk18 h19
  have h17 := ms9C_step 17 ms9C_W17 ms9C_chunk17 h18
  have h16 := ms9C_step 16 ms9C_W16 ms9C_chunk16 h17
  have h15 := ms9C_step 15 ms9C_W15 ms9C_chunk15 h16
  have h14 := ms9C_step 14 ms9C_W14 ms9C_chunk14 h15
  have h13 := ms9C_step 13 ms9C_W13 ms9C_chunk13 h14
  have h12 := ms9C_step 12 ms9C_W12 ms9C_chunk12 h13
  have h11 := ms9C_step 11 ms9C_W11 ms9C_chunk11 h12
  have h10 := ms9C_step 10 ms9C_W10 ms9C_chunk10 h11
  have h9 := ms9C_step 9 ms9C_W9 ms9C_chunk9 h10
  have h8 := ms9C_step 8 ms9C_W8 ms9C_chunk8 h9
  have h7 := ms9C_step 7 ms9C_W7 ms9C_chunk7 h8
  have h6 := ms9C_step 6 ms9C_W6 ms9C_chunk6 h7
  have h5 := ms9C_step 5 ms9C_W5 ms9C_chunk5 h6
  have h4 := ms9C_step 4 ms9C_W4 ms9C_chunk4 h5
  have h3 := ms9C_step 3 ms9C_W3 ms9C_chunk3 h4
  have h2 := ms9C_step 2 ms9C_W2 ms9C_chunk2 h3
  have h1 := ms9C_step 1 ms9C_W1 ms9C_chunk1 h2
  have h0 := ms9C_step 0 ms9C_W0 ms9C_chunk0 h1
  exact h0

/-! ### From the list form to sums over `Fin` -/

theorem ms9C_range_sum (f : ℕ → ℝ) : ((List.range 9).map f).sum = ∑ i : Fin 9, f i := by
  simp [List.range_succ, Fin.sum_univ_succ]

theorem ms9C_form (p y : List ℕ) (hc : ms9C_check p y = true) (t : Fin 10 → ℝ)
    (ht : ∑ m, t m = 0) (par : Fin 9 → Fin 10)
    (hpar : ∀ i : Fin 9, (par i : ℕ) = parentOf p ((i : ℕ) + 1)) :
    0 ≤ ∑ i : Fin 9, (y.getD i 0 : ℝ) * (t i.succ * (t i.succ - t (par i))) ∧
      (∑ i : Fin 9, (y.getD i 0 : ℝ) * (t i.succ * (t i.succ - t (par i))) = 0 → ∀ m, t m = 0) := by
  simp only [ms9C_check, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨hpd, hlen⟩ := hc
  set s : List ℝ := [t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9] with hs
  have h0 : t 0 = -(t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at ht
    have : t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + (t 7 + (t 8 + t 9)))))))) = 0 := by
      simpa using ht
    linarith
  have hT : ∀ q : Fin 10, ms9C_T q s = t q := by
    intro q
    fin_cases q <;> simp [ms9C_T, hs, h0] <;> try ring
  have hg : ∀ i : Fin 9, s.getD i 0 = t i.succ := by
    intro i
    fin_cases i <;> rfl
  have hF := ms9C_F_patU p y s
  rw [ms9C_range_sum] at hF
  have hF2 : ms9C_F (ms9C_patU p y) s =
      2 * ∑ i : Fin 9, (y.getD i 0 : ℝ) * (t i.succ * (t i.succ - t (par i))) := by
    rw [hF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hg i, ← hpar i, hT]
    ring
  have hlen' : s.length ≤ (ms9C_patU p y).length := by simpa [hs] using hlen
  obtain ⟨hnn, hz⟩ := ms9C_pd_sound 9 _ hpd s hlen'
  refine ⟨by linarith, fun h => ?_⟩
  have hs0 := hz (by rw [hF2, h]; ring)
  have h1 : ∀ i : Fin 9, t i.succ = 0 := fun i => by
    rw [← hg i]
    apply hs0
    fin_cases i <;> simp [hs]
  intro m
  cases m using Fin.cases with
  | zero =>
    have e1 : t 1 = 0 := h1 0
    have e2 : t 2 = 0 := h1 1
    have e3 : t 3 = 0 := h1 2
    have e4 : t 4 = 0 := h1 3
    have e5 : t 5 = 0 := h1 4
    have e6 : t 6 = 0 := h1 5
    have e7 : t 7 = 0 := h1 6
    have e8 : t 8 = 0 := h1 7
    have e9 : t 9 = 0 := h1 8
    rw [h0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    norm_num
  | succ i => exact h1 i

theorem pattern_impossible (p : List ℕ) (hp : p ∈ gen 9) (x : Fin 10 → Fin 9 → ℝ)
    (hsum : ∀ c, ∑ m, x m c = 0) (hne : ∃ m, x m ≠ 0)
    (h : ∀ m : Fin 10, m ≠ 0 →
      ∃ q : Fin 10, (q : ℕ) = parentOf p m ∧ dot (x m) (x m) ≤ dot (x m) (x q)) : False := by
  obtain ⟨y, hy⟩ := ms9C_gen_ok p hp
  choose par hpar hle using fun i : Fin 9 => h i.succ (Fin.succ_ne_zero i)
  have hpar' : ∀ i : Fin 9, (par i : ℕ) = parentOf p ((i : ℕ) + 1) := fun i => by
    rw [hpar i, Fin.val_succ]
  let Q : Fin 9 → ℝ := fun c =>
    ∑ i : Fin 9, (y.getD i 0 : ℝ) * (x i.succ c * (x i.succ c - x (par i) c))
  have hQ : ∀ c, 0 ≤ Q c ∧ (Q c = 0 → ∀ m, x m c = 0) := fun c =>
    ms9C_form p y hy (fun m => x m c) (hsum c) par hpar'
  obtain ⟨m0, hm0⟩ := hne
  obtain ⟨c0, hc0⟩ : ∃ c, x m0 c ≠ 0 := by
    by_contra hcon
    exact hm0 (funext fun c => by_contra fun hh => hcon ⟨c, hh⟩)
  have hpos : 0 < Q c0 := lt_of_le_of_ne (hQ c0).1 (fun he => hc0 ((hQ c0).2 he.symm m0))
  have htot : 0 < ∑ c, Q c :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (f := Q) (fun c _ => (hQ c).1) (Finset.mem_univ c0))
  have hswap : ∑ c, Q c = ∑ i : Fin 9, (y.getD i 0 : ℝ) *
      (dot (x i.succ) (x i.succ) - dot (x i.succ) (x (par i))) := by
    simp only [Q, dot]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hneg : ∑ i : Fin 9, (y.getD i 0 : ℝ) *
      (dot (x i.succ) (x i.succ) - dot (x i.succ) (x (par i))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [hle i])
  linarith
-- MS9-PART-C-END

/-! ### Assembly -/
theorem dot_sub_self (a b : Fin 9 → ℝ) :
    dot (a - b) (a - b) = dot a a - 2 * dot a b + dot b b := by
  unfold dot
  simp only [Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun c _ => by ring)

theorem dot_lt_of_le {a b : Fin 9 → ℝ} (h : dot a a ≤ dot a b) (hab : a ≠ b) : dot a a < dot b b := by
  have hpos : 0 < dot (a - b) (a - b) := by
    have hne : ∃ c, a c - b c ≠ 0 := by
      by_contra hcon
      exact hab (funext fun c => sub_eq_zero.mp (not_not.mp (not_exists.mp hcon c)))
    obtain ⟨c0, hc0⟩ := hne
    unfold dot
    calc (0:ℝ) < (a c0 - b c0) * (a c0 - b c0) := mul_self_pos.mpr hc0
      _ ≤ ∑ c, (a - b) c * (a - b) c :=
        Finset.single_le_sum (f := fun c => (a - b) c * (a - b) c)
          (fun c _ => mul_self_nonneg _) (Finset.mem_univ c0)
  rw [dot_sub_self] at hpos
  linarith

theorem no_falling_tree (g : Fin 10 → Fin 9 → ℝ) (hsum : ∀ c, ∑ i, g i c = 0)
    (hinj : ∀ i j, i ≠ j → g i ≠ g j) (r : Fin 10)
    (h : ∀ i, i ≠ r → ∃ j, j ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g j)) : False := by
  classical
  let f : Fin 10 → Fin 10 := fun i => if hi : i = r then r else Classical.choose (h i hi)
  have hfspec : ∀ i, i ≠ r → f i ≠ i ∧ dot (g i) (g i) ≤ dot (g i) (g (f i)) := by
    intro i hi
    have hs := Classical.choose_spec (h i hi)
    simp only [f, dif_neg hi]
    exact hs
  have hf : ∀ i, i ≠ r → dot (g i) (g i) < dot (g (f i)) (g (f i)) := by
    intro i hi
    exact dot_lt_of_le (hfspec i hi).2 (hinj i (f i) (Ne.symm (hfspec i hi).1))
  obtain ⟨e, p, hp, he0, hpar⟩ := exists_preorder f r (fun i => dot (g i) (g i)) hf
  refine pattern_impossible p hp (fun m => g (e m)) ?_ ?_ ?_
  · intro c
    rw [← hsum c]
    exact Equiv.sum_comp e (fun i => g i c)
  · by_contra hcon
    have h0 : g (e 0) = 0 := not_not.mp (not_exists.mp hcon 0)
    have h1 : g (e 1) = 0 := not_not.mp (not_exists.mp hcon 1)
    have hne : e 0 ≠ e 1 := fun heq => absurd (e.injective heq) (by decide)
    exact hinj (e 0) (e 1) hne (h0.trans h1.symm)
  · intro m hm
    have hem : e m ≠ r := by
      intro heq
      apply hm
      apply e.injective
      rw [heq, he0]
    refine ⟨e.symm (f (e m)), hpar m hm, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (hfspec (e m) hem).2

theorem not_main :
    ¬ ∃ v : Fin 10 → Fin 9 → ℝ, AffineIndependent ℝ v ∧ ∃! i, StableFacet v i := by
  rintro ⟨v, hv, r, -, hr⟩
  obtain ⟨g, hsum, hinj, hg⟩ := exists_gradients v hv
  exact no_falling_tree g hsum hinj r (fun i hi => hg i (fun hs => hi (hr i hs)))

/-- Bridge core: an affinely independent simplex all of whose stable facets equal `r` is impossible. -/
theorem ms9R_no_unique (v : Fin 10 → Fin 9 → ℝ) (hv : AffineIndependent ℝ v) (r : Fin 10)
    (hr : ∀ i, StableFacet v i → i = r) : False := by
  obtain ⟨g, hsum, hinj, hg⟩ := exists_gradients v hv
  exact no_falling_tree g hsum hinj r (fun i hi => hg i (fun hs => hi (hr i hs)))

end OMA.Physics.MonostableSimplexNine

-- MS9-RIVAL-STATEMENT (copied verbatim from the statement file, without its theorem main)
/-!
# Physics problem `monostable-homogeneous-simplex-dimension-nine`

Is there a monostable homogeneous simplex in dimension nine?

https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine

## The objects

A `9`-simplex has `10` vertices; they are encoded here as `v : Fin 10 -> EuclideanSpace ℝ (Fin 9)`
and it is nondegenerate when they are affinely independent.

The simplex has uniform density, so its centre of mass `G` is the mean of its vertices
(`centroid`).  The facet `i` is the convex hull of the vertices `v j` with `j != i`.

* A facet `i` is **stable** when the orthogonal projection of `G` onto the affine hull of the
  facet lies in the relative interior of the facet.  Spelled out, that is: a point `p` of the
  affine hull of the facet, i.e. `p = sum j != i, lam j * v j` with `sum j != i, lam j = 1`, all
  of whose barycentric coordinates `lam j` are strictly positive, and which is the orthogonal
  projection, i.e. `G - p` is orthogonal to every direction `v j - p` of the facet.
* The simplex is **monostable** when exactly one of its ten facets is stable
  (`∃! i, Stable v i`).

## The statement

The problem asks whether a monostable homogeneous simplex exists in `ℝ^9`; it is known that none
exists for `d <= 8` and that one exists in dimension `10`.  `main` states the existence in
dimension nine; a disproof is its negation, the assertion that no `9`-simplex has exactly one
stable facet.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

/-- The space `ℝ^9` carrying the simplex. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 9)

/-- The centre of mass of a simplex of uniform density: the mean of its vertices. -/
def centroid (v : Fin 10 → V) : V := (1 / 10 : ℝ) • ∑ i, v i

/-- The vertices span a nondegenerate simplex: they are affinely independent. -/
def Nondegenerate (v : Fin 10 → V) : Prop :=
  AffineIndependent ℝ v

/-- The point of the affine hull of the facet opposite `i` with barycentric coordinates `lam`. -/
def facetPoint (v : Fin 10 → V) (i : Fin 10) (lam : Fin 10 → ℝ) : V :=
  ∑ j ∈ Finset.univ.erase i, lam j • v j

/-- The facet opposite `i` is stable: the orthogonal projection of the centre of mass onto the
affine hull of the facet lies in its relative interior.  Equivalently, it has strictly positive
barycentric coordinates `lam j` (`j != i`) summing to one and the residual `G - p` is orthogonal
to the facet. -/
def Stable (v : Fin 10 → V) (i : Fin 10) : Prop :=
  ∃ lam : Fin 10 → ℝ,
    (∀ j, j ≠ i → 0 < lam j) ∧
      (∑ j ∈ Finset.univ.erase i, lam j) = 1 ∧
      (∀ j, j ≠ i → ⟪centroid v - facetPoint v i lam, v j - facetPoint v i lam⟫_ℝ = 0)

/-- Exactly one facet of the simplex is stable. -/
def Monostable (v : Fin 10 → V) : Prop :=
  ∃! i : Fin 10, Stable v i


/-! ### Bridge to the statement (our `StableFacet` implies the statement's stability) -/

theorem ms9R_inner (x y : V) : ⟪x, y⟫_ℝ = ∑ c, x c * y c := by
  simp [PiLp.inner_apply, mul_comm]

/-- The vertices as plain functions. -/
def ms9R_plain (v : Fin 10 → V) : Fin 10 → Fin 9 → ℝ := fun l c => v l c

theorem ms9R_plain_ai (v : Fin 10 → V) (hv : Nondegenerate v) :
    AffineIndependent ℝ (ms9R_plain v) :=
  AffineIndependent.map' hv (WithLp.linearEquiv 2 ℝ (Fin 9 → ℝ)).toLinearMap.toAffineMap
    (WithLp.linearEquiv 2 ℝ (Fin 9 → ℝ)).injective

theorem ms9R_stable (v : Fin 10 → V) (i : Fin 10)
    (h : OMA.Physics.MonostableSimplexNine.StableFacet (ms9R_plain v) i) : Stable v i := by
  obtain ⟨w, hi, hpos, hsum, horth⟩ := h
  have hsum' : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
    rw [Finset.sum_erase _ hi, hsum]
  have hp : facetPoint v i w = ∑ j, w j • v j :=
    Finset.sum_erase _ (by rw [hi, zero_smul])
  have key : ∀ j l, j ≠ i → l ≠ i → ⟪centroid v - facetPoint v i w, v j - v l⟫_ℝ = 0 := by
    intro j l hj hl
    have h1 := horth j l hj hl
    simp only [ms9R_plain, OMA.Physics.MonostableSimplexNine.centroid] at h1
    rw [ms9R_inner, ← h1, hp]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    simp [centroid, WithLp.ofLp_sum, Finset.sum_apply]
    ring
  refine ⟨w, hpos, hsum', fun j hj => ?_⟩
  have hdec : v j - facetPoint v i w = ∑ l ∈ Finset.univ.erase i, w l • (v j - v l) := by
    simp only [facetPoint, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum', one_smul]
  rw [hdec, inner_sum]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  rw [inner_smul_right, key j l hj (Finset.ne_of_mem_erase hl), mul_zero]

theorem disproof : ¬ ∃ v : Fin 10 → V, Nondegenerate v ∧ Monostable v := by
  rintro ⟨v, hv, r, -, hr⟩
  exact OMA.Physics.MonostableSimplexNine.ms9R_no_unique (ms9R_plain v) (ms9R_plain_ai v hv) r
    (fun i hs => hr i (ms9R_stable v i hs))

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
