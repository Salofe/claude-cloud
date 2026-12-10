# arxiv-2307.00440  PROVE (tower arcs of a frieze over Z[sqrt 2]; Lemmas 2, 3, Cor. 1 of the paper)

## Formal claim
N m : Nat, f : Nat -> Nat -> Real, 2m+3 <= N, IsFrieze N f, i.e.
 (F1) i,j < N -> (f i j = 0 iff i = j)   (F2) i+1 < N -> f i (i+1) = 1   (F3) f (N-1) 0 = 1
 (F4) i,j < N -> f i j = f j i           (F5) i<k<j<l<N -> f i j * f k l = f i l * f j k + f i k * f j l,
 (A) 1 <= i <= m+1 -> f i (N-i) = 1,
 (B) 1 <= i <= m -> f i (N-1-i) = sqrt 2 and f (i+1) (N-i) = sqrt 2.
Then for n <= m, with (s_n, d_n) = sd n (s_0=0, d_0=1, s' = sqrt2 s + d, d' = sqrt2 d + s):
 (a) f 1 (1+n) = s_n  (b) f 1 (N-1-n) = d_n  (c) f (N-1) (N-1-n) = s_n  (d) f (N-1) (1+n) = d_n
 (e) s_n + d_n = (1+sqrt2)^n  (f) f 0 (1+n) = (1+sqrt2)^n  (g) f 0 (N-1-n) = (1+sqrt2)^n.
True as written (results proved in the paper; the open Conjecture 1 is not stated). Nat subtraction is harmless:
N >= 2m+3 and n <= m give 1+n <= m+1 < m+2 <= N-1-n, all indices < N; omega settles every side condition.

## Proof
L0 (e): induction on n, no hypotheses: s_{n+1}+d_{n+1} = (sqrt2+1)(s_n+d_n); simp [sd, pow_succ]; ring.
L1 (a)-(d) jointly, by induction on n (statement: n <= m -> the four equations).
 n = 0: (a) f 1 1 = 0 by F1; (b) f 1 (N-1) = 1 by A (i=1); (c) f (N-1)(N-1) = 0 by F1; (d) f (N-1) 1 = f 1 (N-1) = 1 by F4, A.
 Step to k = n+1 <= m, case n = 0 (k = 1), directly:
  (a) f 1 2 = 1 (F2) = s_1;  (b) f 1 (N-2) = sqrt2 (B, i=1, first) = d_1;
  (c) f (N-1)(N-2) = f (N-2)(N-1) = 1 (F4, F2) = s_1;  (d) f (N-1) 2 = f 2 (N-1) = sqrt2 (F4; B i=1, second) = d_1.
 Step to k = n+1 <= m, case n >= 1 (k >= 2). IH: f 1 k = s_n, f 1 (N-k) = d_n, f (N-1)(N-k) = s_n, f (N-1) k = d_n
 (rewrite N-1-n = N-k and 1+n = k). Known values: f k (N-k) = 1 (A), f k (k+1) = 1 (F2), f (N-1-k)(N-k) = 1 (F2 with
 N-1-k+1 = N-k), f k (N-1-k) = sqrt2 and f (k+1)(N-k) = sqrt2 (B, i = k). Apply F5 to the quadruples (i,k,j,l):
  (a) (1, k, k+1, N-k):   f 1 (k+1) * f k (N-k) = f 1 (N-k) * f (k+1) k + f 1 k * f (k+1)(N-k)
        so f 1 (1+k) = d_n * 1 + s_n * sqrt2 = s_{n+1}.
  (b) (1, k, N-1-k, N-k): f 1 (N-1-k) * f k (N-k) = f 1 (N-k) * f (N-1-k) k + f 1 k * f (N-1-k)(N-k)
        so f 1 (N-1-k) = d_n * sqrt2 + s_n * 1 = d_{n+1}.
  (c) (k, N-1-k, N-k, N-1): f k (N-k) * f (N-1-k)(N-1) = f k (N-1) * f (N-k)(N-1-k) + f k (N-1-k) * f (N-k)(N-1)
        so f (N-1)(N-1-k) = d_n * 1 + sqrt2 * s_n = s_{n+1}   (F4 on each swapped pair).
  (d) (k, k+1, N-k, N-1):  f k (N-k) * f (k+1)(N-1) = f k (N-1) * f (N-k)(k+1) + f k (k+1) * f (N-k)(N-1)
        so f (N-1)(1+k) = d_n * sqrt2 + 1 * s_n = d_{n+1}.
  Order conditions: 1 < k needs k >= 2 (this is why k = 1 is separate); k+1 < N-k and k < N-1-k from N >= 2k+3;
  N-k < N-1 from k >= 2.
L2 (f),(g) from (a)-(d) and (e):
 n = 0: f 0 1 = 1 (F2), f 0 (N-1) = f (N-1) 0 = 1 (F4, F3).
 n >= 1: F5 on (0, 1, 1+n, N-1): f 0 (1+n) * f 1 (N-1) = f 0 (N-1) * f (1+n) 1 + f 0 1 * f (1+n)(N-1), i.e.
   f 0 (1+n) = s_n + d_n.   F5 on (0, 1, N-1-n, N-1): f 0 (N-1-n) * f 1 (N-1) = f 0 (N-1) * f (N-1-n) 1 + f 0 1 *
   f (N-1-n)(N-1), i.e. f 0 (N-1-n) = d_n + s_n.  Then rewrite with (e).

## Lean notes
- Destructure IsFrieze; keep F4 as a rewriting tool `hs i j (hi) (hj)`; produce each index fact by omega.
- State the induction as: forall n, n <= m -> P n, P the conjunction (a)-(d); `sd` unfolds by `simp only [sd]` (structural
  recursion equations sd.eq_2 / `show sd (n+1) = _ from rfl`).
- Index rewrites needed: N - 1 - (n+1) = N - (n+2)..., do them with `have e : N - 1 - n = N - (n+1) := by omega` and rw;
  easier: generalize a := N - 1 - n etc. after proving the needed order facts with omega.
- Final algebra: each equation is linear in the unknown after substituting the known values; `linarith`/`nlinarith`
  not needed, use `rw` then `ring` or `linear_combination h`.

## Size and risk
120-160 lines; pure bookkeeping, no hidden mathematics. All uses of F5 checked by hand above.
Two open PRs carry this id: check rivals before building.
