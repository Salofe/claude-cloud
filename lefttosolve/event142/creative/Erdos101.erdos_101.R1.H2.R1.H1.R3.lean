import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1

-- Reduction Erdos101.erdos_101.R1.H2.R1.H1.R3 of step Erdos101.erdos_101.R1.H2.R1.H1 (Erdős Problem 101)
-- Credit: @Salofe

/-!
# Four-point lines on an irreducible curve: from rich lines to collinear triples

The step bounds by `ε n²` the number of lines through exactly four points of a set `S` of at
most `n` points, no five on a line, lying on an irreducible plane curve `F = 0` of degree
between `4` and `d`. The literature on point sets on curves (Elekes and Szabó, How to find
groups?, and the later work on their theorem) counts collinear triples rather than rich lines,
so we pass to that count.

* `H1` (a combinatorial bridge, valid for every finite planar set): the number of lines
  through exactly four points of `S` is at most the number of ordered collinear triples of
  distinct points of `S`. Each such line contains three distinct points of `S`, and two
  distinct points of `S` determine the line, so different lines give different triples.
* `H2` (the core in the Elekes and Szabó form): on an irreducible curve of degree between `4`
  and `d` (in particular not a line, a conic or a cubic), `n` points with no five on a line
  span at most `ε n²` ordered collinear triples of distinct points once `n` is large.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Rich lines versus collinear triples: a finite planar set has at most as many lines with
exactly four of its points as ordered collinear triples of distinct points. -/
def H1 : Prop :=
  ∀ S : Finset ℝ²,
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      ((S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))).card

/-- Collinear triples on an irreducible curve of degree at least four are `o(n²)`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (((S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))).card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1.H1 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d ε hε
  refine ⟨N, fun n hn S hS hnc F hF h4 hd hzero => ?_⟩
  have hle : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
      (((S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))).card : ℝ) := by
    exact_mod_cast h1 S
  exact hle.trans (hN n hn S hS hnc F hF h4 hd hzero)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
