# plan oeis-a293858 -- PROVE (definition unpacking + small computation), ~90-130 lines

## Exact formal claim (three conjuncts)
(1) forall n, Even n -> (exists q <= n/2, q.Prime /\ (n-q).Prime) ->
    exists p P, p = nearest n /\ p <= n/2 /\ p.Prime /\ (n-p).Prime /\ P.SortedGT /\
      (forall q, q ∈ P <-> q.Prime /\ p < q /\ q <= n/2) /\ (forall q ∈ P, ¬ (n-q).Prime) /\
      (forall q <= n/2, q.Prime -> (n-q).Prime -> n - 2*p <= n - 2*q) /\
      P.length = failureCount n /\ (Nat.Prime (n/2) -> P = [])
(2) recordPrefix 148 = [16, 44, 92, 148]
(3) failureCount 16 = 1 /\ failureCount 44 = 2
with goodPrimes n = (range (n/2+1)).filter (p.Prime /\ (n-p).Prime), nearest n = (goodPrimes n).sup id,
failedPrimes n = (range (n/2+1)).filter (p.Prime /\ nearest n < p), failureCount = card.
It is true; Python replica gives recordPrefix 148 = [16,44,92,148], failureCount 16,44,92,148 = 1,2,3,4.
NOTE: this does not state any open question (flag risk HIGH: a worked example / finite check).

## Proof of (1)
Let n, hn : Even n, <q0, hq0le, hq0p, hq0c>.
a. q0 ∈ goodPrimes n (Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le). So goodPrimes n is nonempty.
b. `Finset.exists_mem_eq_sup (goodPrimes n) hne id` gives p0 ∈ goodPrimes n with nearest n = p0.
   Take p := nearest n; from membership: p <= n/2, p.Prime, (n-p).Prime.
c. P := (failedPrimes n).sort (· >= ·).  `Finset.sortedGT_sort` gives P.SortedGT;
   `Finset.mem_sort` + mem_filter + mem_range + Nat.lt_succ_iff give
   q ∈ P <-> q.Prime /\ p < q /\ q <= n/2 (reorder with tauto/constructor);
   `Finset.length_sort` gives P.length = failureCount n (unfold failureCount).
d. forall q ∈ P, ¬ (n-q).Prime: if (n-q).Prime then q ∈ goodPrimes n, so q <= (goodPrimes n).sup id = p
   by `Finset.le_sup (f := id)`, contradicting p < q.
e. forall q <= n/2 prime with n-q prime: q ∈ goodPrimes, q <= p by le_sup, so n - 2*p <= n - 2*q (omega).
f. Nat.Prime (n/2) -> P = []: obtain <k, rfl> := hn (n = k + k), (k+k)/2 = k and (k+k) - k = k (omega),
   so n/2 ∈ goodPrimes n and n/2 <= p. Any q ∈ P has p < q <= n/2: impossible.
   `List.eq_nil_iff_forall_not_mem`.

## Proof of (2), (3)
Try first: `by decide +kernel` (Mathlib's `Nat.decidablePrime` is the kernel-friendly
`decidable_of_iff' _ prime_def_lt'` instance; numbers are <= 148, 73 values of n, each with <= 75
candidates: roughly 1e6-1e7 kernel steps; may need `set_option maxRecDepth 100000 in`).
If that is too slow or gets stuck on Finset.sup / Multiset quotients, use the fallback:
  - own Bool trial-division prime test `pr : N -> Bool` (Nat.rec, bounded by n) and a bridge
    `forall m < 149, (pr m = true <-> m.Prime)` by `decide +kernel` (or interval_cases + norm_num);
  - a Nat/List version fcL n := ((List.range (n/2+1)).filter (fun p => pr p && nr n < p)).length where
    nr n is the fold max of good p; prove `failureCount n = fcL n` for n <= 148 generically
    (Finset.card of filter over range = List.length of List.filter over List.range:
    `Finset.range`, `Finset.filter_val`, `Multiset.coe_filter`, `List.range`), and
    nearest n = nr n via `Finset.sup` over a range as a fold (or prove both by decide per n is fine:
    `forall n : Fin 149, failureCount n = fcL n` by decide +kernel);
  - then recordPrefix 148 unfolds to a foldl over List.range 73; `simp only [recordPrefix]; decide +kernel`.
(3) is the same computation for two values: `by decide +kernel` (or `by constructor <;> decide`).

## Pitfalls
- lint: no `#` (write Finset.card), no double quotes.
- `Finset.sort` argument order in this Mathlib: `Finset.sort s r` (see Mathlib/Data/Finset/Sort.lean,
  `sortedGT_sort (s) : (sort s (· ≥ ·)).SortedGT`, `length_sort`, `mem_sort`).
- In (1) give p explicitly as `nearest n` so `p = nearest n` is `rfl`.

## Size / risk
~90-130 lines; feasibility 8 for the proof. Statement flag risk: high.
