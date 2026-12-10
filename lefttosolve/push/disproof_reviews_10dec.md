# Disproof reviews, 10 Dec (two skeptical reviewers each: INTENT lens + MATHEMATICIAN lens)

Rule: file a staged disproof only if both votes are 'genuine'; anything else is held for the user's OK (held.txt).

## Cleared (REVIEWED-OK; filed automatically when the statement merges)
- mo-103200
- mo-143728
- mo-151590
- mo-213032
- mo-214610
- mo-255229
- mo-269913
- mo-30176
- mo-350885
- mo-359939
- mo-372983
- mo-384866
- mo-392511
- mo-421011
- mo-447306
- mo-62068
- mo-7097

## Held (needs the user's OK): verdicts and reasons
- mo-180689 gap/gap The disproof takes m = 0 constraints, n = 1 and c = 0. The feasible set is then all of R, which has no extreme points, while c = 0 trivially attains its minimum. Every counterexample has this shape: a nonempty polyhedron has a vertex exactly when it contains no line, so the claim fails only on polyh || The disproof uses m = 0, n = 1, c = 0. With no constraints the feasible set is all of R, which has no extreme points (v is the midpoint of v-1 and v+1), yet the zero objective trivially attains its minimum. The asker plans to "find all the vertices of the polyhedron" {AX >= b}, so they assume a poly
- mo-389425 genuine/gap The docstring says the statement is the degree-zero case, on the discrete manifolds X = Y = ℕ, of the decomposition the MathOverflow question proposes: every de Rham class on X×Y is a finite sum of products of closed forms on X and Y, and the question puts no compactness condition on the manifolds.  || The counterexample is correct: take X = Y = ℕ as discrete 0-manifolds and the diagonal class α(x,y) = δ_xy. If it were a sum of n products, the (n+1)×(n+1) identity matrix would factor through rank n, which is impossible. But the MO question asks for a geometric or analytic proof of the Künneth form
- oeis-a166597 gap/gap The counterexample is the gap from 2 to 3: 1/(log 2)^2 ≈ 2.08, which beats 72/(log 31397)^2 ≈ 0.6715. The ratio is also larger at p = 3, 5 and 7. These are exactly the "anomalous" small primes that the cited Cramér-Shanks-Granville convention leaves out (OEIS A111943 says "Primes less than 23 are an || The disproof uses p=2, q=3 (gap 1): 1/(log 2)^2 ≈ 2.08 is larger than 72/(log 31397)^2 ≈ 0.6715. A Python check of all primes below 100000 finds that only 2, 3, 5 and 7 beat the squared-log bound, and the merit part holds everywhere. Those four small primes are the usual exceptions that Cramér–Shank
- mo-116080 genuine/gap The statement copies the MathOverflow 116080 formulas correctly (I checked the source text): a, b, c, d acting on e_a, e_b, e_c, e_d, with μ = 1 - q^-2. The disproof shows these formulas violate bc = cb, a relation of C_q[SL2] under every convention and one that any left or right module must satisfy || The disproof sets q=2 and uses only bc=cb: with the formulas as transcribed, b.(c.e_a) = mu^2 e_d but c.(b.e_a) = q mu^2 e_d. That computation is correct. But the source paper (Gomez-Majid, arXiv math/0110323, lines 183-186) has b.e_b = q mu e_d, and the MO asker dropped that q when copying the form
- mo-208354 gap/gap The disproof uses X0: it lies in C[X0,X1] but is not invariant, because under the statement's convention, S(u) with the adjoint action, the invariants are only C[X2]. That convention is the wrong reading of the MathOverflow guess. MO 208354 guesses C[u]^u = C[g_1], where C[u] is the polynomial funct || The counterexample is that X0 lies in C[X0,X1] but is not invariant, because the statement's action e2(a0 d/de1 - a1 d/de0) makes X0 go to -a1*X2. That action is the adjoint action on S(u), polynomials on u*, where the invariants are C[e2]. The asker's C[u] means polynomial functions on u, S(u*), wi
- mo-445329 genuine/gap The statement's docstring says the MO display "(SS*+λ)^{-1}A ∈ A'" is false and sets out to refute it. In the tracial M_2 model, SS* is really the identity, and both inverse identities force R = (1/(1+t))·id with no junk or degenerate values. The proof's counterexample is the natural one: n=2, t=1,  || The counterexample is M_2(C) with the trace vector Omega = I, so Delta = 1, S = J and (SS*+1)^{-1} = (1/2)id; with A = E12 and B = E21, (1/2)AB = (1/2)E11 differs from (1/2)BA = (1/2)E22, so the operator (SS*+lambda)^{-1}A is not in the commutant. That refutes only the literal operator reading of th
- mo-505990 genuine/gap The MathOverflow question (fetched through the API) asks whether the pointwise identity <dd^c w, w^w> = 2(n-1)^2|theta|^2 - 2|dw|^2 + 2(n-1) d*theta holds, using its own conventions d^c = i(dbar - d) and d* = -*d*. The statement encodes that identity for n = 2 on the compact Hermitian torus with met || The counterexample is f = 2 + sin x at x = π/2, where f = 3, f' = 0 and f'' = -1. Under the statement's choice ω = +f(dx∧dy + du∧dv), the left side is 2f''/f² = -2/9 and the right side is 2d*θ = -2f''/f² = 2/9. Together these force f'' ≡ 0, so the identity fails exactly when the sign of the Kähler f
- mo-219810 gap/gap The counterexample is X = Unit with the Dirac measure and u = 0. No map from a one-point space can push the Dirac measure onto Lebesgue measure on (0,1), so this only shows that the statement leaves out Brenier's nondegeneracy hypothesis (u#μ absolutely continuous, which forces an atomless space). T || The counterexample is a one-point probability space (Unit with the Dirac measure), u ≡ 0 and Ω = (0,1). It works because no map from a single point can push a Dirac mass forward to Lebesgue measure, which gives singletons measure 0. That only refutes the asker's loose paraphrase of Brenier's theorem
- mo-438565 genuine/gap The MO question (fetched via the StackExchange API) defines L(X,s) as ∏(1 - F p^{-s deg x}) with no inverse and asks why it equals ζ(X,s) = ∏(1 - Nm^{-s})^{-1}. The Lean statement encodes that formula exactly for the constant coefficient, and its docstring announces a one-closed-point counterexample || The counterexample is p=2, A=F_2, s=1. There is one closed point with residue degree 1, so the left side is 1-2^-1 = 1/2 and the right side is (1-1/2)^-1 = 2. The arithmetic is correct, but the statement is false only because the MO asker dropped the exponent -1 from the L-series, and the statement 
- mo-77153 genuine/gap MO 77153 asks whether, for a henselian local ring A and a finite flat A-algebra B, the map B -> B/N (N the nilradical) always has a section. The asker already expects it can fail and gives counterexamples over imperfect fields. The statement formalizes exactly that universal claim with standard Math || The counterexample is A = B = Z/4: B/N = F_2, and there is no ring map F_2 -> Z/4. That is correct for the formal statement and for the rival's docstring. But the MO asker said in a comment within minutes of posting: "I'm assuming that B/N is flat over A." That assumption forces A to be reduced, so 

## Update 07:10 UTC
Cleared (REVIEWED-OK): mo-263006, mo-362481, mo-355250 (filed #245436).
Held:
- mo-408947 genuine/gap The intended claim really is false. The statement says every functorial OFS on a thin double category is "pro-friendly", the MO author doubts this, and the docstring says "a counterexample here suffices". A non-degenerate example shows it fails: the chain 0<1<2 with E={0≤1}, M={1≤2}, K(a,b)=max(a,mi || The counterexample has two objects {false, true}. The vertical category is indiscrete, so every arrow is an iso, E = M = all arrows, and this is the trivial OFS. The horizontal preorder is ≤, and the chosen factorisation middle is K x y = !x, which routes id_false through the isomorphic object true;
- mo-448365 genuine/gap MO 448365 asks for any site with a non-subcanonical ("supercanonical") topology that has a non-invertible map between principal bundles that are only locally trivial there. The statement's docstring says it is meant to be refuted ("a single covering arrow suffices for the counterexample"). Our count || The counterexample takes P = Q = ℕ over a point with the trivial group ℕˣ and f = const 0, in the top topology. The covering arrow is Empty → Unit, so "locally trivial" holds only vacuously, because both fiber products are empty. These are not principal bundles in the MathOverflow asker's sense: the
- mo-466125 gap/gap The counterexample is n=2, k=1, V = span{det}. It satisfies the hypothesis only because the statement asks for right-invariance under S(O(k)×O(n-k)) (det-1 block matrices), copying the MO text's mistaken claim that O(n)/S(O(k)×O(n-k)) is the Grassmannian. Then det(x·diag(-1,1)) = -det x, so no nonze || The counterexample is n=2, k=1, V = span{det} on O(2). det is unchanged by right multiplication by S(O(1)xO(1)) = {I, -I} and by left multiplication by any matrix of determinant 1, but it changes sign under right multiplication by diag(-1,1), so it is not a function of the plane. The trick works for
- mo-408947: being rebuilt with a non-degenerate 3-chain witness (07:10), then re-reviewed.

- 07:12 UTC: mo-408947 rebuilt with a non-degenerate witness (Fin 3 chain, reflective OFS E = id+(0<=1), M = id+(1<=2), K = max a (min b 1), H = id+(0,2)); accepted; two reviews genuine -> REVIEWED-OK, unheld (statement #168023 not yet on main; watcher files at merge).

## 07:26 UTC batch (13 staged items)
- REVIEWED-OK (genuine/genuine): mo-160646 (Li_{-3} not injective: z = sqrt3 - 2 and 0 both map to 0),
  mo-313840 (corner compatibility U(0) = 0 fails for U = 1). Both statements still pending merge; the watcher files them.
- HELD (genuine/gap, needs the user's OK): mo-261512 (d=1 case of a homogenization question; 1D gives the harmonic
  mean), mo-323554 (k=0, g2 = dx^2/(1+x^2) has no lower bound c*g1), mo-504227 (circle, multiplier allowed; 1-dim only).
- Not disproofs (positive proofs; meta said "not disproof", which my scan and mon_autofile misread): mo-291365,
  mo-319950, mo-32345, mo-324153, mo-325569, mo-33417, mo-334719, mo-335946. apply_reviews had put 7 of them in
  held.txt; removed at 07:27, and apply_reviews/mon_autofile now decide by OMA.disproof in proof.lean, not meta text.
