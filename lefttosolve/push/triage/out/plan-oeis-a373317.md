# plan oeis-a373317 -- PROVE (finite check n < 1000 + weight bound), ~150-200 lines

## Exact formal claim
For every `extra : N -> List Char` with `(ranks (extra i)).sum <= 216` for all i, every fuel, n with
`0 < n < 1000^fuel`:  `hasImbalance n (spell extra fuel 0 n) <-> n ∈ terms`
(terms = [17,25,100,115,116,144,157,182,184,186,191,193,199,223,236]).
`hasImbalance n w := exists i : Fin (w.length+1), Nat.dist (w.take i).sum (w.drop i).sum = n` (both end cuts).
`spell extra (f+1) i n = spell extra f (i+1) (n/1000) ++ (if n % 1000 = 0 then [] else triple (n%1000) ++ scale extra i)`,
`scale extra i = ranks (if i < 22 then scaleNames[i]! else extra i)`, `scale extra 0 = []`.

## Numeric evidence (Python replica of the Lean defs)
- {n in 1..999 : hasImbalance n (triple n)} = terms exactly.
- max over 1..999 of (triple n).sum = 314 (n = 777); "thousand" = 102; max standard scale weight = 216
  (quattuordecillion), so every scale weight <= 216 using the hypothesis for i >= 22.
- for 1000 <= n < 300000 the total weight is <= 723 < n and no n has the property.

## Proof
L0. `spell extra f i 0 = []` (induction on f; `Nat.zero_div`, `Nat.zero_mod`).
L1 (weights, by `decide`/`decide +kernel`, quantifier-free finite checks):
   (a) forall m < 1000, (triple m).sum <= 314   (Nat.rec/`List.all (List.range 1000)` form, or
       `forall m : Fin 1000`);  (b) forall i < 22, (ranks scaleNames[i]!).sum <= 216;
   (c) (scale extra 1).sum = 102 (this is `ranks thousand`; `simp [scale]; decide`), (scale extra 0) = [].
   Hence (d): for all i, (scale extra i).sum <= 216  (split on i < 22; else the hypothesis on extra).
L2 (crude bound) forall f i m, (spell extra f i m).sum <= 530 * m.
   Induction on f (generalizing i m). Step: sum = sum(spell f (i+1) (m/1000)) + (if m%1000=0 then 0 else
   (triple (m%1000)).sum + (scale extra i).sum) <= 530*(m/1000) + (if m%1000 = 0 then 0 else 530).
   If m%1000 = 0: 530*(m/1000) <= 530*m.  Else m >= 1 and m/1000 + 1 <= m (omega), so <= 530*m.
   (Use `List.sum_append`; `Nat.mod_lt`.)
L3 (small n) for 0 < n < 1000 and fuel >= 1 (forced by n < 1000^fuel, since 1000^0 = 1):
   spell extra (f+1) 0 n = spell extra f 1 (n/1000) ++ (triple n ++ scale extra 0) = [] ++ triple n ++ []
   (n/1000 = 0 by Nat.div_eq_of_lt, L0, n%1000 = n ≠ 0). So the list is `triple n`.
   Finite check C: forall n < 1000, 0 < n -> (hasImbalance n (triple n) <-> n ∈ terms).
   Make it kernel-friendly: define a Bool checker
     imb (n : N) (w : List N) : Bool := go over prefix sums (pre, rest): Nat.dist pre rest.sum == n || ...
   prove `imb n w = true <-> hasImbalance n w` once (induction on w with a generalized prefix, or simply
   show hasImbalance is decidable: it is `exists i : Fin _, _ = _`, so `Nat.decEq` + `Fin` fintype gives a
   Decidable instance automatically and `decide +kernel` on
   `forall n : Fin 1000, 0 < n.val -> (hasImbalance n (triple n) <-> n.val ∈ terms)` may just work;
   if too slow, split 1000 into 10 chunks or use the Bool checker).  999 names, each <= 24 letters,
   <= 25 cuts: about 6e5 elementary list steps, fine for the kernel.
L4 (large n) for n >= 1000 (so fuel = f+2): unfold spell twice:
   list = (spell extra f 2 (n/1000/1000) ++ g1) ++ g0, with
   g0.sum <= 314 + 0, g1.sum <= 314 + 102, first part <= 530 * (n/1000/1000) by L2.
   Total W <= 530*(n/1000000) + 730 < n for n >= 1000 (omega after `Nat.div_div_eq_div_mul`).
   Then no cut works: `Nat.dist a b <= a + b` (Nat.dist_le_add? else unfold: dist a b = (a-b)+(b-a) <= a+b,
   omega) and (take i).sum + (drop i).sum = W (`List.sum_take_add_sum_drop`), so dist <= W < n, never = n.
   Also n ∉ terms since n >= 1000 > 236 (`decide`/simp [terms]; omega).
Main: `by_cases h : n < 1000` -> L3 + C; else L4 gives both sides false.

## Where the difficulty is
- Kernel evaluation through `Char.toNat`, `List.getElem!` (`units[n]!`), `List.take/drop`. Mitigation: first
  prove by `decide`/`rfl` 3 literal lemmas `unitsR : List (List N)` etc. is not needed if `decide +kernel`
  copes; otherwise define numeric tables (lists of rank lists) and prove `ranks (units[k]!) = tableU[k]!`
  for k < 20 by `decide`, then rewrite `triple` to a Nat-only function `tripleN` with
  `forall m < 1000, triple m = tripleN m` by `decide +kernel`.
- `extra` is a variable: keep it out of every `decide` goal (only `triple`, `terms`, `scaleNames` appear).
- Do not use `#` cardinality notation or double quotes (lint); chars as 'a' are fine.

## Size / risk
~150-200 lines; feasibility 7. Statement flag risk: low/medium (it is the OEIS "full" claim with
Branicky's bound, a finite verification plus an easy tail bound).
