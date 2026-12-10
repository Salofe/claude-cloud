# Helper h8 status (10 Dec 2026, ~01:05 UTC)

- Slice 1520..1667 of lefttosolve/push/candidates_all.json: all 148 ids are already SOLVED on the
  site (checked /api/problems/<id> for every id; solvers caa1982, jleguina, justusklocke-cloud, ...).
- Whole candidates_all.json (2,597 ids): only 1 id (oeis-a007780) still lacks statements/<id>.lean on
  upstream main (shallow clone of main at 00:04 UTC). The list is exhausted.
- data/extra2.json: only 170 OEIS rows lack a statement on main; nearly all are open/infeasible
  (Goldbach/Collatz/prime constellations, English number names, Tchuka Ruma sporadic terms, ...).
- Pivot: looking for proof-only targets among the 6,157 OEIS statements on main without
  proofs/<id>.lean (proof-only results go to pairs/<id>/proof.lean with meta.json notes
  "statement on main", to be filed as single-file PRs titled with the id).

## Final (10 Dec, ~01:40 UTC): no pairs produced; nothing feasible left in the pool

- Proof-only scan: 6,157 OEIS statements on upstream main have no proofs/<id>.lean. Filtered for
  counting / g.f. / recurrence / Barker-Hardin types: only A146123 and A146126 remain (n X n arrays of
  squares with every (n-3) X (n-3) [resp. (n-2) X (n-2)] subblock summing to 4 [resp. 5], each entry equal
  to a neighbour; kind open, difficulty 45, no pending proof, othersWorking 0 at 01:20 UTC).
  Brute force (pairs/notes-h8/a146123_bruteforce.py) reproduces a(5..9) = 1, 540, 4120, 12188, 31000;
  entries are 0/1 only (a 4 would need an equal neighbour, so a block sum of 8). But at n = 9 the
  solutions fall into 7,424 distinct one-placement types over the 7 x 7 row/column classes
  (3 top, middle, 3 bottom), so an all-n Lean classification looks like days of work. Lease released (too_hard).
- The rest of the unproved OEIS statements are open problems (Sun-type representation conjectures,
  primes, asymptotics, packings, kissing numbers, Goldbach variants) or huge computations
  (A140454 needs primality tests up to 10^18; A275904 a recurrence of order 6.8 million).
- FORMALIZATION GAPS (trivially provable statements on main; NOT filed, per the standing rule to ask
  the user first, LEARNINGS U4):
  * oeis-a271673: `theorem main : ∀ n : ℕ, 0 ≤ a n` with `a : ℕ → ℕ` (proof: `fun n => Nat.zero_le _`).
  * oeis-a350417: `a` is defined as the literal list of OEIS data, and main is
    `a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7` (proof: `by decide` or `⟨rfl, rfl, rfl, rfl, rfl⟩`).
  Both are probably flagged or held, since nobody has filed them.
- Suggestion for the main session: helper capacity on OEIS pairs is now idle. The live upstream
  activity (PR numbers around 242,1xx) is in mo-* questions, reduction steps and batch PRs.

## v2/v2b slices (main-session message 00:55 UTC; checked ~02:10 UTC)
Every id in candidates_v2.json 226..251 and candidates_v2b.json 238..271 already has statements/<id>.lean
on upstream main (so these are proof-only targets). 34 of the 60 already have proofs/<id>.lean on main.
The 26 without a proof and why I skipped them:
- 2D cellular automata x-axis (A279143 Rule 137, A279144, A284026, A284027; open, d37, 20 pts, free):
  the Rule-137 state is not eventually periodic. The centre has period 6 only up to L1 radius ~40-60 and
  the nested structure keeps growing, so the x-axis needs a closed form for the whole growing 2D
  pattern. Not doable today; a 2D pattern-closure approach would be a multi-hour research job.
- Open problems: A237588 (sigma(n) = 2n - 1 only for powers of 2), A228947 (s(n) = phi(n) only for
  n = 2), A400802/A401036/A401119 (APN exponents, Dobbertin), A087970 (Collatz maxima), A112695
  (Collatz), A053617/A165545 (non-D-finite), A263613, A075127, A016729, A214294 (packing bound),
  A235112, A239273/A118738 (asymptotics), A215594, A399145, A347943, A022558, A029766.
