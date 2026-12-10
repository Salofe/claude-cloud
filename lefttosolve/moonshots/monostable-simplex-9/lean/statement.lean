import Mathlib

/-!
# Is there a monostable homogeneous simplex in dimension nine?

Physics problem `monostable-homogeneous-simplex-dimension-nine` (posed by R. J. MacG. Dawson, 1985).

A nondegenerate simplex in `ℝ⁹` is given by ten affinely independent vertices `v 0, …, v 9`. Its centroid `G`
(the centre of mass of the homogeneous solid simplex) is the mean of the vertices. The facet opposite to vertex `i`
is the convex hull of the other nine vertices. That facet is *stable* when the orthogonal projection of `G` onto the
affine hull of the facet lies in the relative interior of the facet: the simplex can rest on that facet on a
horizontal floor. The simplex is *monostable* when exactly one of its ten facets is stable.

`main` states that a monostable simplex exists in `ℝ⁹`. Known: none exists in dimension at most 8
(Dawson and Finbow, Monostatic simplexes III, 2001) and they exist in dimension 10 (Dawson, 1985).

Conventions.
* Points of `ℝ⁹` are functions `Fin 9 → ℝ`; the inner product is written out as `∑ c, x c * y c`.
* A point of the relative interior of the facet opposite `i` is a combination `∑ l, w l • v l` with `w i = 0`,
  `w l > 0` for `l ≠ i` and `∑ l, w l = 1` (the nine vertices of the facet are affinely independent).
* Such a point `p` is the orthogonal projection of `G` onto the affine hull of the facet exactly when `G - p` is
  orthogonal to every difference `v j - v k` of two vertices of the facet.
-/

namespace OMA.Physics.MonostableSimplexNine

/-- The centroid of the simplex with vertices `v`: the mean of its ten vertices. -/
noncomputable def centroid (v : Fin 10 → Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun c => (∑ l, v l c) / 10

/-- The facet opposite to vertex `i` is stable: some point `p = ∑ l, w l • v l` of the relative interior of that
facet (`w i = 0`, the other weights positive, total weight one) is the foot of the perpendicular from the
centroid to the affine hull of the facet (`centroid v - p` is orthogonal to `v j - v k` for all vertices
`v j`, `v k` of the facet). -/
def StableFacet (v : Fin 10 → Fin 9 → ℝ) (i : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ, w i = 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ ∑ j, w j = 1 ∧
    ∀ j k, j ≠ i → k ≠ i →
      ∑ c, (centroid v c - ∑ l, w l * v l c) * (v j c - v k c) = 0

/-- There is a monostable simplex in dimension nine: ten affinely independent points of `ℝ⁹` such that exactly
one facet of the simplex they span is stable. -/
theorem main :
    ∃ v : Fin 10 → Fin 9 → ℝ, AffineIndependent ℝ v ∧ ∃! i, StableFacet v i := by
  sorry

end OMA.Physics.MonostableSimplexNine
