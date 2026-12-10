import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
import Mathlib

/-!
# Rich lines versus collinear triples

Each line through exactly four points of `S` contains three distinct points of `S`, which form
a collinear triple; two distinct points determine their line, so the map is injective.
-/

open EuclideanGeometry
open scoped Classical

namespace OMA.Helpers

theorem rl101_line_eq {p q x y : ℝ²} (hxy : x ≠ y) (hx : x ∈ line[ℝ, p, q])
    (hy : y ∈ line[ℝ, p, q]) : line[ℝ, p, q] = line[ℝ, x, y] := by
  apply le_antisymm
  · have hp : p ∈ line[ℝ, x, y] := by
      have hc : Collinear ℝ ({x, y, p} : Set ℝ²) :=
        collinear_triple_of_mem_affineSpan_pair hx hy (left_mem_affineSpan_pair ℝ p q)
      exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    have hq : q ∈ line[ℝ, x, y] := by
      have hc : Collinear ℝ ({x, y, q} : Set ℝ²) :=
        collinear_triple_of_mem_affineSpan_pair hx hy (right_mem_affineSpan_pair ℝ p q)
      exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    exact affineSpan_pair_le_of_mem_of_mem hp hq
  · exact affineSpan_pair_le_of_mem_of_mem hx hy

theorem rl101_mem_lines {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L) ∧ ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := by
  simp only [linesWithPointsFor, Set.mem_ofPred_eq] at hL
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, h4⟩ := hL
  exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, h4⟩

theorem rl101_main (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      ((S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))).card := by
  set T := (S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²)) with hT
  have hex : ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
      ∃ t ∈ T, t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.2 ∈ L := by
    intro L hL
    obtain ⟨⟨p, -, q, -, -, rfl⟩, h4⟩ := rl101_mem_lines hL
    have hfin : ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)).Finite :=
      Set.Finite.inter_of_right S.finite_toSet _
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff hfin).1 (by rw [h4]; norm_num)
    refine ⟨(a, b, c), ?_, ha.1, hb.1, hc.1⟩
    rw [hT, Finset.mem_filter]
    refine ⟨?_, hab, hac, hbc, collinear_triple_of_mem_affineSpan_pair ha.1 hb.1 hc.1⟩
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_coe.1 ha.2, Finset.mem_coe.1 hb.2, Finset.mem_coe.1 hc.2⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² := fun L =>
    if h : ∃ t ∈ T, t.1 ∈ L ∧ t.2.1 ∈ L ∧ t.2.2 ∈ L then h.choose else 0
  have hf : ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
      f L ∈ T ∧ (f L).1 ∈ L ∧ (f L).2.1 ∈ L ∧ (f L).2.2 ∈ L := by
    intro L hL
    have h := hex L hL
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hinj : Set.InjOn f (linesWithPointsFor 4 (S : Set ℝ²)) := by
    intro L₁ h₁ L₂ h₂ heq
    obtain ⟨hT₁, hx₁, hy₁, -⟩ := hf L₁ h₁
    obtain ⟨-, hx₂, hy₂, -⟩ := hf L₂ h₂
    rw [heq] at hx₁ hy₁ hT₁
    have hne : (f L₂).1 ≠ (f L₂).2.1 := by
      rw [hT, Finset.mem_filter] at hT₁
      exact hT₁.2.1
    obtain ⟨⟨p₁, -, q₁, -, -, rfl⟩, -⟩ := rl101_mem_lines h₁
    obtain ⟨⟨p₂, -, q₂, -, -, rfl⟩, -⟩ := rl101_mem_lines h₂
    exact (rl101_line_eq hne hx₁ hy₁).trans (rl101_line_eq hne hx₂ hy₂).symm
  have := Set.ncard_le_ncard_of_injOn f (fun L hL => Finset.mem_coe.2 (hf L hL).1) hinj
    (T : Set (ℝ² × ℝ² × ℝ²)).toFinite
  rwa [Set.ncard_coe_finset] at this

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3.H1 := OMA.Helpers.rl101_main
