# arxiv-2401.11015  DISPROVE (genuine counterexample: Hopf cone times a line)

## Formal claim (statement file, namespace OMA.S_arxiv_2401_11015)
For all finite-dim real inner product spaces E, B (Type), 2 <= finrank B, finrank B odd, finrank B < finrank E,
f : E -> B with f 0 = 0, exists x with f x != 0, eps0 > 0, f AnalyticOnNhd on closedBall 0 eps0,
IsMilnorRadius f eps0, 0 < eps <= eps0, exists x with |x| = eps and f x = 0:
exists eta0 > 0, for all 0 < eta <= eta0: HasPlanners (TubeMap f eps eta) 3 AND NOT HasPlanners (TubeMap f eps eta) 2.
Paper (Conjecture after Cor. 4.4): TC(Milnor tube map) = 3 for p odd, nonempty link. The authors write
"We do not know an analytic map germ ... with p odd and not empty link such that TC(f|) = 2".

## Counterexample (a real one, not a formalization slip)
E = EuclideanSpace R (Fin 5), B = EuclideanSpace R (Fin 3), eps0 = eps = 1,
f x = ( x0^2+x1^2-x2^2-x3^2 , 2 x0 x3 + 2 x1 x2 , -2 x0 x2 + 2 x1 x3 )      (x4 does not occur)
This is the cone of the Hopf map (f(z) = z i conj(z) on quaternions z = x0+x1 i+x2 j+x3 k) times the x4-line.
Write n2 = x0^2+x1^2+x2^2+x3^2. Then |f x| = n2. Zero set = x4-axis, link = {+-e4} nonempty.
The tube {|x| <= 1, |f x| = eta} is S^3(sqrt eta) x interval and the tube map is the Hopf fibration, which has
TWO planners (topological complexity of the Hopf fibration is 2, below TC(S^2) = 3). So `NOT HasPlanners .. 2`
fails for EVERY eta > 0. Disproof: assume main, instantiate, get eta0, take eta = eta0, build the 2 planners.

## Steps for Lean (OMA.disproof : NOT type_of main)
1. Hypotheses on dimensions: finrank_euclideanSpace_fin gives 3 and 5; 2 <= 3, Odd 3, 3 < 5.
2. f 0 = 0 (simp); f (single 0 1) != 0. Norm: lemma hnorm : |f x| = n2 x  (EuclideanSpace.norm_eq, Fin.sum_univ_three,
   sum of squares = n2^2 by ring, Real.sqrt_sq).
3. Analytic: every coordinate is a polynomial in the continuous linear coordinate maps (EuclideanSpace.proj i);
   AnalyticAt.pi + PiLp.analyticOn_toLp (Mathlib/Analysis/Analytic/WithLp.lean), or write f as a sum of
   (polynomial) smul (EuclideanSpace.single i 1) and use AnalyticAt.smul / add / mul / analyticAt_const.
4. Derivative: HasFDerivAt f (D x) x with
   D x u = ( 2(x0u0+x1u1-x2u2-x3u3), 2(x3u0+x2u1+x1u2+x0u3), 2(-x2u0+x3u1-x0u2+x1u3) )
   (hasStrictFDerivAt_euclidean in Analysis/InnerProductSpace/Calculus.lean reduces to coordinates; or f = beta x x for a
   bounded bilinear beta). The three rows r1,r2,r3 of D x are pairwise orthogonal with r_i.r_i = 4 n2 (checked, ring).
   Radial z = |z|^2 has derivative u -> 2<x,u> (hasStrictFDerivAt_norm_sq); pair via HasFDerivAt.prodMk.
5. IsMilnorRadius, part (a): f x != 0 gives n2 != 0. Surjective: for v take u = (v1 r1 + v2 r2 + v3 r3)/(4 n2)
   (fifth coordinate 0); D x u = v by field_simp; ring.
6. Part (b): claim S := {y | f y != 0 and NOT Surjective (fderiv (f,Radial) y)} is inside the closed set {y | y4 = 0}.
   Proof: if y4 != 0 and n2 y != 0, for target (v, r) take u = u_z + c e4, u_z as in step 5,
   c = (r - 2 (y0 u0+y1 u1+y2 u2+y3 u3)) / (2 y4); then D y u = v and 2<y,u> = r. So closure S is inside {y4 = 0}
   (closure_minimal, isClosed_eq). If x in closure S and f x = 0: x4 = 0 and n2 x = |f x| = 0, so all xi = 0, x = 0.
7. Link: x = single 4 1, |x| = 1, f x = 0.
8. Two planners for X = Tube f 1 eta, Y = sphere 0 eta (any eta > 0). For q = (x, y): facts h1 : n2 x = eta (from hnorm),
   h2 : y0^2+y1^2+y2^2 = eta^2 (y on the sphere; coordinates of y are y0,y1,y2 = y1,y2,y3 below), |x|^2 = n2 + x4^2 <= 1.
   Let ip = <f x, y>. U1 = {q | y != -f x}, U2 = {q | y != f x}: open (f continuous, isClosed_eq), cover everything
   because y = f x = -f x forces f x = 0 while |f x| = eta > 0.
   End vectors in R^4 (z = (x0,x1,x2,x3), all checked by computer algebra):
   v1 = ( eta x0 + x0 y1 - x2 y3 + x3 y2,  eta x1 + x1 y1 + x2 y2 + x3 y3,
          eta x2 - x0 y3 + x1 y2 - x2 y1,  eta x3 + x0 y2 + x1 y3 - x3 y1 )            (= eta z - y z i)
   v2 = ( -eta x2 - x0 y3 + x1 y2 - x2 y1, -eta x3 + x0 y2 + x1 y3 - x3 y1,
          eta x0 - x0 y1 + x2 y3 - x3 y2,   eta x1 - x1 y1 - x2 y2 - x3 y3 )           (= eta z j + y z k)
   Path for chart k: u(t) = (1-t) eta z + t v_k,  N(u) = sum of the 4 squares,
   s q t = ( sqrt(eta) u(t)/sqrt(N(u(t))) , x4 )  in R^5 (same x4).
9. Identities (after replacing eta by n2; hy : y1^2+y2^2+y3^2 = n2^2; F = the three coordinates of f on R^4):
   - n2 * F_i(v1) - N(v1) y_i = c_i * (y1^2+y2^2+y3^2 - n2^2) with
     c_1 = -n2 (x0^2+x1^2-x2^2-x3^2 + y1), c_2 = -n2 (2x0x3+2x1x2 + y2), c_3 = n2 (2x0x2-2x1x3 - y3)
   - same for v2 with c_1 = n2 (x0^2+x1^2-x2^2-x3^2 - y1), c_2 = n2 (2x0x3+2x1x2 - y2), c_3 = -n2 (2x0x2-2x1x3 + y3)
     (use linear_combination c_i * hy). N(v_k) = 2 n2 (n2^2 +- ip) + n2 * (hy-defect).
   - <v1, z> = n2^2 + ip (pure ring identity);  <v2, zj> = n2^2 - ip with zj = (-x2,-x3,x0,x1); <z, zj> = 0.
   - |y + f x|^2 = |y|^2 + 2 ip + n2^2, so on U1: ip > -eta^2 (else all y_i = -f_i); on U2: ip < eta^2.
10. N(u(t)) > 0 on [0,1]: chart 1: <u(t), z> = eta^2 + t ip > 0 (t = 0 clear; t > 0: t ip > -t eta^2 >= -eta^2), so u != 0.
    Chart 2: if u(t) = 0 then <u(t), zj> = t (eta^2 - ip) = 0 so t = 0, but u(0) = eta z != 0 (n2 = eta > 0).
11. Membership in the tube: n2 of the R^4 part is eta (homogeneity: (sqrt eta)^2 N/N), so |f (s q t)| = eta and
    |s q t|^2 = eta + x4^2 = |x|^2 <= 1. Start: t = 0 gives u = eta z, N = eta^3, sqrt(eta) eta z / (eta sqrt eta) = z.
    End: f (s q 1) = eta F(v_k)/N(v_k) = y by step 9 (f is homogeneous of degree 2). Sphere-subtype equality by Subtype.ext.
12. Continuity of (q, t) -> s q t: Continuous.subtype_mk; coordinates are polynomials in continuous coordinates times
    (Real.sqrt N)^-1 with N != 0 (Continuous.div / Real.continuous_sqrt.comp); toLp continuity for EuclideanSpace.

## Evidence
sympy: all identities of step 9 reduce to 0 (cofactors above); numpy: 20000 random (x, y, eta) incl. near the excluded
antipodes: start/end/tube errors < 3e-12; rank Df = 3 whenever z != 0, rank D(f,rho) = 4 whenever z != 0 and x4 != 0,
rank 3 on x4 = 0. Paper text checked: the conjecture is exactly "TC(f|) = 3 for p odd, nonempty link".

## Size and risk
About 350-500 lines. Hard parts: fderiv bookkeeping on EuclideanSpace (steps 4-6) and the subtype/continuity plumbing
of step 12. No deep mathematics remains. Keep everything in coordinates and close identities with ring/linear_combination.

## Note for the owner (formalization slip, NOT used above)
The statement is also false for a trivial reason: `exists x, f x != 0` is global while analyticity is only assumed on the
ball. f = 0 on {|x| < 2}, a nonzero constant outside, satisfies every hypothesis with an EMPTY tube, and HasPlanners 2
holds vacuously on an empty domain. That gap disproof would be about 80 lines, but it needs the owner's decision.
