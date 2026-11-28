# Erdős 50 — literature and exact-structure notes (researcher 4, 28 Nov 2026)

Status legend: [LIT] = statement read in the cited source; [PROVED] = proved in this file; [HEUR] = heuristic;
[NUM] = numerical observation. Nothing here is formalized.

## 1. What the literature actually contains

Sources read in full or in the relevant part (all open access copies):

1. P. Erdős, Some of my favourite problems in number theory, combinatorics, and geometry, Resenhas 2 (1995)
   165-186 (ime.usp.br copy). Exact wording, p. 6: "Schoenberg proved about 70 years ago that phi(n) has a
   distribution function ... I proved that the distribution function is purely singular. Denote the distribution
   function by f(x). Is it true that for no x can f(x) have a finite positive derivative? (250 dollars for a
   proof or disproof.)" No hint of a method.
2. P. Erdős, On the distribution of numbers of the form sigma(n)/n and on some related questions, Pacific J.
   Math. 52 (1974) 59-65. Introduction (for g = distribution function of sigma(n)/n): "its derivative is almost
   everywhere 0. As far as I know it is not known if the derivative can take any other value. It is easy to see
   that the derivative from the right of g(c) for c = sigma(n)/n is infinity, but it is doubtful if the
   derivative from the left exists. I do not know if the derivative from the right (or left) can take any value
   other than 0 or infinity. It is easy to see that there is a dense set of values of c for which the derivative
   does not exist from the left and from the right." Theorem of the paper: the modulus of continuity bound
   F(x; a, a + 1/t) < c x / log t, best possible. So the question is already there in 1974, in the stronger
   one-sided form, and is stated as unknown.
3. P. Erdős, On the distribution function of additive arithmetical functions and on some related problems
   (Rend. Sem. Mat. Fis. Milano 1957): only restates pure singularity; nothing on derivatives.
4. V. Toulmonde, Module de continuité de la fonction de répartition de phi(n)/n, Acta Arith. 121 (2006)
   367-402 (impan.pl copy). With G(t) = density{phi(n)/n <= t}, K(t) = sum_{phi(n)/n = t} 1/n
   (= 1/phi(m) for t = phi(m)/m, m squarefree), A(eps) = {phi(n)/n : n <= eps^(-1/8)},
   L(x) = exp(sqrt(log x loglog x)):
   - Théorème 1: uniformly for 0 < eps < 1/3 and t in A(eps),
       G(t) - G(t - eps t) = K(t) (G(1) - G(1 - eps)) + O(L(1/eps)^(-1/5)),
       G(t (1-eps)^(-1)) - G(t) = O(L(1/eps)^(-1/5)).
   - Théorème 2: sup_t {G(t) - G(t - eps t)} = G(1) - G(1 - eps) + O(L(1/eps)^(-1/5)), the sup being attained
     within theta of t = 1/2.
   - Théorème 3: for r > 1, M_r(eps) = int_0^infty {G(t) - G(t - eps t)}^r dt/t
       = C_r e^(-r gamma) eps (log 1/eps)^(-r) (1 - U_r(eps)), C_r = prod_p (1 + (p-1)^(-r)) = sum_k mu(k)^2/phi(k)^r.
   - Théorème A/C (from Erdős and from [5] below): G(1) - G(1 - eps) = e^(-gamma)/log(1/eps) + O(log^-2).
5. G. Tenenbaum, V. Toulmonde, Sur le comportement local de la répartition de l'indicatrice d'Euler, Funct.
   Approx. Comment. Math. 35 (2006) 321-338 (author copy). Théorème 1.2: asymptotic expansion
   1 - G(1 - 1/sigma) = sum_{n < N} g_n (log sigma)^(-n) + O(|g_N| (log sigma)^(-N) + L(sigma)^(-c)),
   g_1 = e^(-gamma), g_2 = 0, g_3 = -pi^2 e^(-gamma)/12, g_n ~ e^(-gamma) (-1)^n (n-3)!. Théorème 1.1 is a Perron
   formula with the smooth approximation lambda_0(s) of the Laplace transform. Only the point t = 1 is treated.
6. J.-M. Deshouillers, M. Hassani, A note on the distribution function of phi(p-1)/(p-1), J. Aust. Math. Soc. 93
   (2012) 77-83: the shifted-prime distribution function is not differentiable (from the left) at any
   phi(m)/m, m even; proof by moments. They remark that "the nature of the support of the limiting distribution
   is not known" and cite Toulmonde for local behaviour. Nothing on points outside the value set.
7. erdosproblems metadata (teorth/erdosproblems, data/problems.yaml): problem 50 status "open", last update
   2025-08-31; conjectures.io lists it with no submissions (week of 28 Nov 2026). Searches for 2020-2026 work on
   the derivative question returned nothing.

### Verdict on the literature
- Proved: one-sided derivative = +infinity at every value t = phi(m)/m on the side where the spike sits
  (Erdős 1974 remark; quantitative form Toulmonde Th. 1). On the other side of an atom only the bound
  O(L(1/eps)^(-1/5)) is known, which is far larger than eps, so even the one-sided derivative there is open
  (Erdős 1974: "doubtful if the derivative from the left exists").
- Proved: derivative 0 Lebesgue-a.e. (pure singularity), sharp modulus of continuity, L^r norms of the modulus.
- NOT proved anywhere: existence or non-existence of a point with finite positive derivative, one-sided or
  two-sided. No paper claims a result in either direction; no partial result restricts the set of candidate
  points beyond "not a value phi(m)/m". The question is genuinely open in the literature.

