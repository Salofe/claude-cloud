import OMAStatements.S_mo_437069

namespace OMA.Helpers

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem m437_pred (hconn : G.Connected) (v w : V) (i : ℕ) (h : G.dist v w = i + 1) :
    ∃ u, G.Adj u w ∧ G.dist v u = i := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w v
  rw [G.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | cons hadj q =>
    rename_i u
    refine ⟨u, hadj.symm, ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h1 : G.dist u v ≤ i := by
      have := G.dist_le q
      omega
    have h2 : G.dist w v ≤ G.dist w u + G.dist u v :=
      (hconn.preconnected u v).dist_triangle_right w
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, @SimpleGraph.dist_comm _ G w v, h] at h2
    rw [G.dist_comm]
    omega

theorem m437_step (hconn : G.Connected) (d : ℕ) (hreg : G.IsRegularOfDegree d) (v : V)
    (i : ℕ) (hi : 1 ≤ i) :
    (univ.filter (fun w => G.dist v w = i + 1)).card ≤
      (d - 1) * (univ.filter (fun w => G.dist v w = i)).card := by
  classical
  set S := univ.filter (fun w => G.dist v w = i + 1)
  set T := univ.filter (fun w => G.dist v w = i)
  have hsub : S ⊆ T.biUnion (fun u => (G.neighborFinset u).filter (fun w => w ∈ S)) := by
    intro w hw
    have hw' : G.dist v w = i + 1 := (mem_filter.mp hw).2
    obtain ⟨u, hadj, hu⟩ := m437_pred G hconn v w i hw'
    rw [mem_biUnion]
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj, hw⟩⟩
  have hbound : ∀ u ∈ T, ((G.neighborFinset u).filter (fun w => w ∈ S)).card ≤ d - 1 := by
    intro u hu
    have hu' : G.dist v u = i := (mem_filter.mp hu).2
    obtain ⟨x, hxu, hx⟩ := m437_pred G hconn v u (i - 1) (by omega)
    have hxn : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hxu.symm
    have hxS : x ∉ (G.neighborFinset u).filter (fun w => w ∈ S) := by
      intro hm
      have := (mem_filter.mp (mem_filter.mp hm).2).2
      omega
    have hss : (G.neighborFinset u).filter (fun w => w ∈ S) ⊆ (G.neighborFinset u).erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun h => hxS (h ▸ hy), (mem_filter.mp hy).1⟩
    calc ((G.neighborFinset u).filter (fun w => w ∈ S)).card
        ≤ ((G.neighborFinset u).erase x).card := card_le_card hss
      _ = d - 1 := by
        rw [card_erase_of_mem hxn, G.card_neighborFinset_eq_degree, hreg u]
  calc S.card ≤ (T.biUnion (fun u => (G.neighborFinset u).filter (fun w => w ∈ S))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ T, ((G.neighborFinset u).filter (fun w => w ∈ S)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ T, (d - 1) := sum_le_sum hbound
    _ = (d - 1) * T.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem m437_sphere (hconn : G.Connected) (d : ℕ) (hreg : G.IsRegularOfDegree d) (v : V) :
    ∀ i : ℕ, (univ.filter (fun w => G.dist v w = i + 1)).card ≤
      d * (d - 1) ^ i := by
  classical
  intro i
  induction i with
  | zero =>
    simp only [pow_zero, mul_one]
    have hsub : univ.filter (fun w => G.dist v w = 1) ⊆ G.neighborFinset v := by
      intro w hw
      exact (G.mem_neighborFinset v w).mpr
        (SimpleGraph.dist_eq_one_iff_adj.mp (mem_filter.mp hw).2)
    calc _ ≤ (G.neighborFinset v).card := card_le_card hsub
      _ = d := by rw [G.card_neighborFinset_eq_degree, hreg v]
  | succ i ih =>
    have := m437_step G hconn d hreg v (i + 1) (by omega)
    calc _ ≤ (d - 1) * (univ.filter (fun w => G.dist v w = i + 1)).card := by
          exact this
      _ ≤ (d - 1) * (d * (d - 1) ^ i) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (i + 1) := by ring

theorem m437_ball (hconn : G.Connected) (d : ℕ) (hreg : G.IsRegularOfDegree d) (v : V)
    (r : ℕ) : (OMA.S_mo_437069.reachedVertices G v r).card ≤
      1 + d * ∑ i ∈ range r, (d - 1) ^ i := by
  classical
  have hsub : OMA.S_mo_437069.reachedVertices G v r ⊆
      (range (r + 1)).biUnion (fun i => univ.filter (fun w => G.dist v w = i)) := by
    intro w hw
    unfold OMA.S_mo_437069.reachedVertices at hw
    rw [mem_biUnion]
    have : G.dist v w ≤ r := by simpa using hw
    exact ⟨G.dist v w, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have h0 : (univ.filter (fun w => G.dist v w = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have ha' := (hconn.preconnected v a).dist_eq_zero_iff.mp (mem_filter.mp ha).2
    have hb' := (hconn.preconnected v b).dist_eq_zero_iff.mp (mem_filter.mp hb).2
    rw [← ha', ← hb']
  calc _ ≤ ((range (r + 1)).biUnion (fun i => univ.filter (fun w => G.dist v w = i))).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ range (r + 1), (univ.filter (fun w => G.dist v w = i)).card := card_biUnion_le
    _ = (univ.filter (fun w => G.dist v w = 0)).card +
          ∑ i ∈ range r, (univ.filter (fun w => G.dist v w = i + 1)).card := by
        rw [sum_range_succ', add_comm]
    _ ≤ 1 + ∑ i ∈ range r, d * (d - 1) ^ i := by
        apply add_le_add h0
        apply sum_le_sum
        intro i _
        exact m437_sphere G hconn d hreg v i
    _ = 1 + d * ∑ i ∈ range r, (d - 1) ^ i := by rw [mul_sum]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hconn d hreg v r
  have hball := OMA.Helpers.m437_ball G hconn d hreg v r
  refine ⟨hball, fun l M p hl hd hlM hcard => ?_⟩
  subst hd
  have hsum : (∑ i ∈ Finset.range r, ((l : ℝ)) ^ i) * ((l : ℝ) - 1) = (l : ℝ) ^ r - 1 :=
    geom_sum_mul _ r
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hS0 : 0 ≤ ∑ i ∈ Finset.range r, ((l : ℝ)) ^ i :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have hlM' : (l : ℝ) ^ r ≤ M := by exact_mod_cast hlM
  have hballR : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤
      1 + ((l : ℝ) + 1) * ∑ i ∈ Finset.range r, ((l : ℝ)) ^ i := by
    have : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤
        ((1 + (l + 1) * ∑ i ∈ Finset.range r, (l + 1 - 1) ^ i : ℕ) : ℝ) := by
      exact_mod_cast hball
    simpa using this
  have hkey : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤ 3 * M := by
    nlinarith
  have hV : (Fintype.card V : ℝ) = (M : ℝ) ^ 2 * p := by exact_mod_cast hcard
  rw [hV]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hlM'
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
