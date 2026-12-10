# Disproof reviews, 10 Dec (two skeptical reviewers each: INTENT lens + MATHEMATICIAN lens)

Rule: file a staged disproof only if both votes are 'genuine'; anything else is held for the user's OK (held.txt).

## Cleared (REVIEWED-OK; filed automatically when the statement merges)
- mo-103200
- mo-143728
- mo-151590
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
