# notes-c396 — witness search for Erdos396.erdos_396.R1.H2.R1.H2 (18 consecutive factors)

Goal: n with n(n-1)...(n-17) | C(2n,n). Status at 22:10 UTC, 28 Nov: PARTIAL, no witness yet.

READ THIS FIRST
- What exists: a validated structured search (pent396.c, v6), a tested Lean certificate generator (gen396_18.py),
  an independent checker (verify396.py), a measured and end-to-end-checked yield model, and two background workers
  (nice 15) in /root/oma/.oma/scratch-c396/run that keep scanning.  Nothing is proved; no Lean file for the step.
- Yield: about 1.2e-14 .. 1.5e-14 per candidate, 2 candidates per sieved integer y, 35-50 ns per y on one vCPU here
  => one expected witness per 15-23 core-days of this VM; about 15-22 hours on a 16-thread desktop CPU (estimate).
- If a witness appears it is appended to creative/WITNESS-c396.txt and /root/oma/.oma/scratch-c396/WITNESS-c396.txt.
  Then: python3 verify396.py N 18 ; python3 gen396_18.py N 18 /root/oma/proofs/Erdos396.erdos_396.R1.H2.R1.H2.lean ;
  lint ; check.sh ; copy to snipes/ ; READY file with the line: 0 Erdos396.erdos_396.R1.H2.R1
- Sections below are in chronological order; the last sections (v6, cost summary, ideas) are the current state.

## Facts checked
- OEIS A375077 fetched 28 Nov: last term a(16) = 20021368432952099 (17 factors). No a(17) known.
- Dehorty gist: exhaustive sieve ~1.4e9 n/s on a 16-thread desktop (about 1e8 n/s per thread).
  a(17) expected near 1e17..1e18 => exhaustive needs ~1e9..1e10 thread-seconds. Hopeless here (2 cores x 3 h = 2e4).

## Plan
1. Measure pass rates in the pentagonal family n = t(3t-1)/2 + c (7 split shifts).
2. Look for extra structure (see sections below).

## Measurements (28 Nov, 21:00-21:25 UTC)
- Known witnesses k=13..16 factored (fac.py): no visible structure; most shifts are far smoother than sqrt(n)
  (largest prime typically 1e-3..0.3 of sqrt(n)); 2-3 shifts per witness have a prime in (sqrt(n), sqrt(2n)).
- Monte Carlo (mc1.c, exact factoring, T = 1e9, n ~ 1.5e18..6e18, 2e5 samples):
  * random n: each shift passes (large primes) with rate 0.121 +- 0.001.
  * pentagonal family n = t(3t-1)/2 + c: split shifts pass at 0.34..0.51 each (product 1.9e-3), but they are
    correlated: all 7 split shifts pass jointly at 8.25e-4 (165/2e5).
  * generic shifts in the family pass at only 0.103..0.111 (not 0.121): the split shifts take all the
    divisibility by small primes (pentagonal residues mod p), so the generic shifts are rougher.
    Product over the 11 generic shifts = 2.2e-11.
  * => success probability per candidate (t, c, sign) about 8.25e-4 * 2.2e-11 = 1.8e-14 (was guessed 3e-13).
- Carry rule for a large prime p of a split factor (derived, used in the sieve): with y1=(s-w)/2, y2=(s+w)/2,
  n - j = y1*y2/6, p | y, sigma = y/p, X = sigma*(p*sigma +- w) mod 6p; carry at position 2 iff X > 3p.
  For p much larger than sigma this depends only on sigma mod 12 and the sign: half of the 14 factors are
  "hostile" (may not contain a large prime), whatever the class of s mod 12 (6, 7 or 8 friendly of 14).

## Program (first version v1; the current one is pent396.c = v6, see the later sections)
- Stage 1: segmented sieve on the integer line y (all 14 split factors of a given s are among 20 consecutive y),
  exact carry test for every prime >= 1024 of each factor (smaller primes are verified at the end).
- Stage 2: for each survivor and c in {0,1,2}: trial division < 2048 via n mod p, Miller-Rabin on cofactors
  (prime cofactor > sqrt(2n) => reject), then bounded Brent rho rounds (128-bit Montgomery), exact Kummer check
  of every prime found, final full verification of all 18 shifts and all primes (verify_full).
- Validation: K=6 on y in [3e5,1.3e6): 113 witnesses, identical to the Python brute force (bf.py + fac.py).

## Results after the first engineering pass (21:20-21:40 UTC)
- v1 (reference), v2 (2x faster), v3 (another 20%); sources now in c396-tools/pent396_v*_reference.c. All three give
  identical counts on test ranges. Validation of v3: K=6 witness list on y in [3e5,1.3e6) identical to brute force (113);
  stage-1 survivor set on y in [1e7,1.015e7) identical to an exact Python computation (134 values of s).
- Stage-1 survival (all 14 split factors pass for primes >= 1024): 9.5e-4 .. 1.07e-3 per s (y = 1e9 .. 3e13).
  By class of s mod 12: 11 -> 1.84e-3, 1 -> 8.3e-4, 7 -> 8.8e-4, 5 -> 3.4e-4 (8, 7, 7, 6 friendly factors).
- Exact generic statistics among stage-1 survivors (measure mode, y = 5e9, n ~ 4e18, 383433 (s,c) candidates):
  mean pass rate 0.1052 per generic shift; histogram of number passing (0..7): 112440 146365 86110 30346 7008
  1030 118 16 (binomial would give 112890 145980 85820 30268 7117 1171 138 11.6).
  Pairwise ratio P(j and j')/(P(j)P(j')) = 0.9927 overall (231602 pairs) -> under a pairwise model the joint
  probability of all 11 is about 0.9927^55 = 0.67 times the product: 0.67 * 0.1052^11 = 1.2e-11.
  (Same effect explains why the known least witnesses are 3-7x later than 0.121^-K.)
- => p0 = P(witness) per candidate (s,c) ~ 1e-3 * 1.2e-11 ~ 1.1e-14 at n ~ 4e18, somewhat less for larger n.
  One witness expected per ~1e14 candidates, i.e. y up to ~5e13 (s ~ 1e14, n ~ 4e26).
- Throughput of v3 on this VM (one core, machine loaded): 46 ns per y at y = 1e11, 52 ns at 3e12, 79 ns at 3e13
  (2 candidates per y).  Stage 1 (sieve + scan) is ~78% of the time, stage 2 ~22%.
- => cost of one expected witness: about 5e13 y * 60-80 ns = 3e6 .. 4e6 core-seconds on this VM (35-45 core-days).
  This session has ~1.5e4 core-seconds => chance of a witness here well under 1%.

## Rates at the size where a witness is expected (measured 21:40 UTC, y = 3e13, n ~ 1.5e26)
- stage-1 survival 1.06e-3 per s; generic pass rate 0.108 per shift (12765 candidates; histogram 0..5 passes:
  3566 4886 2998 1015 272 28); pair ratio 0.973 +- 0.011 (consistent with the 0.9927 measured at n ~ 4e18).
- p0 ~ 1.06e-3 * 0.67 * 0.108^11 ~ 1.7e-14 per (s,c); 2 candidates per y => 3.3e-14 per y at this size,
  ~2.2e-14 per y near y = 5e9.  Integrated from y = 3.4e8: one expected witness by y ~ 3e13..4.5e13
  (s ~ 6e13..9e13, n ~ 1.5e26..3.5e26).  This is an estimate from measured factors, not a guarantee.
- v3 throughput at y = 3e13: 72 ns per y with segment 2^19 (stage 1 ~65%, stage 2 ~35%); 46 ns at y = 1e11.
- Total cost of one expected witness: ~2e6 core-seconds of this VM (about 23 core-days).
  Exhaustive search (1e8 n/s per thread, witness density ~0.2*0.121^18 = 6e-18): ~1.6e9 core-seconds.
  The structured search is roughly 500-1000 times cheaper, but still far above this session's budget.

## Lean side is ready (tested 21:42 UTC)
- gen396_18.py N K OUT [test] writes the proof file: Kummer lemma + full factorization of the product +
  carry positions; primes < 2e7 by norm_num, larger primes by Lucas certificates (Mathlib lucas_primality)
  with modular powers computed by an own fuel-based binary exponentiation (erdos396_pm) evaluated by
  decide +kernel.  (norm_num alone fails above ~1e9: kernel deep recursion.)
- Tests (standalone theorem "exists n, descFactorial n K | centralBinom n", import Mathlib only):
  * K = 17, n = 20021368432952099 (the known record): compiles in 15 s, 74 primes, 5 Lucas certificates.
  * K = 9, n = 150000012801725273140271626 (found by pent396v3 in 1 s; confirmed by cert396.py and by
    verify396.py): compiles in 9 s, 40 primes up to 13635118631899, 20 Lucas certificates;
    axioms: propext, Classical.choice, Quot.sound.  File kept: test-K9-n1.5e26.lean.
  * A mock file with the real step header passes tools/lint.py (ok: true, target
    OMA.R_Erdos396_erdos_396_R1_H2_R1.H2).  check.sh was NOT run on a real proof (no witness yet).
- When a witness N is found:  python3 verify396.py N 18 ;
  python3 gen396_18.py N 18 /root/oma/proofs/Erdos396.erdos_396.R1.H2.R1.H2.lean ; then lint + check.sh.
  Marker line for READY file: 0 Erdos396.erdos_396.R1.H2.R1

## Operational lesson (cost me the logs of the first runs)
- Files inside the git work tree get replaced by the orchestrator's periodic commit/sync (identical mtimes on
  several files; a process holding an open stdout/stderr then writes into a dead inode). The first v1 run and
  parts of the v2/v3 logs were lost that way. Fix: the program now re-opens PREFIX.log / PREFIX.wit for every
  write, also appends witnesses to $WITFILE and $WITFILE2, and the runs live outside the git tree.

## How to resume / run elsewhere
- Run directory (this machine): /root/oma/.oma/scratch-c396/run  (worker.sh, binary pent396_v6o, *.ckpt, *.log).
  Stop: pkill -f worker.sh ; pkill -f pent396_v6o .  Restart: bash c396-tools/resume_run.sh  (idempotent; finished ranges return at
  once, unfinished ones resume from PREFIX.ckpt).  Coverage report: python3 c396-tools/coverage.py .
  A witness would be appended to creative/WITNESS-c396.txt and /root/oma/.oma/scratch-c396/WITNESS-c396.txt.
- Any Linux x86-64 box:  gcc -O3 -march=native -o pent396 pent396.c -lm ;
  cp pent396 c396-tools/ ; cd c396-tools ; ./launch.sh NPROC START STEP NCHUNKS   (one process per hardware thread).
  Arguments of the binary: y_start y_end prefix [K=18] [measure=0] [cmask=7] [log2 segment=16].
  s = 2y+1 runs over both pentagonal families; n = (s^2-1)/24 + c.  Witness lines start with WITNESS.
- Ranges covered so far are listed in COVERAGE-c396.md (python3 c396-tools/coverage.py > COVERAGE-c396.md).

## Cross-checks (21:50-21:56 UTC)
- Sibling agent cx measured the same family independently (notes-cx.md section 2: split joint 7.2e-4..7.9e-4,
  generic product 1.56e-11, density ~1e-14) and showed by search (apsq.py) that 7 squares is the maximum in any
  18-term arithmetic progression, so no better quadratic family exists. cx also measured the triangular family
  n = (m^2-1)/8 on the same sieve: 57% extra yield per sieved integer. I did NOT add it: its stage-1 survivors are
  4.5x more numerous and each is ~10x less likely to be a witness, so with the present stage-2 cost (6-17
  microseconds per candidate) it would roughly double the run time for +57% yield.
- Stage 1 of v3 at y = 3e13: survivor set on 6e4 consecutive y identical to the exact Python computation (43
  values of s); counts on 4e7 y identical to the v1 reference (28570 survivors, 3520 after the cheap filter).
- Small primes (verified only in the final exact check): fraction of candidates that pass the final check after
  passing everything else: 234/265 = 0.88 at n ~ 7e19 and 23/24 at n ~ 1.5e26 (K = 9 runs). So p0 gets a
  factor ~0.9 (assumed similar for K = 18; not measured there).

## Yield model checked end to end (21:50-22:03 UTC)
The model  P(witness) = P(stage 1) * prod(generic rates) * 0.9927^(pairs) * P(small primes)  was tested where
witnesses are frequent enough to count (same program, smaller K, n ~ 2e20):
- K = 11 (6 generic shifts), y in [4e10, 4.15e10): 7610782 stage-1 survivors, 27 witnesses found;
  model: 7.61e6 * 3.9e-6 (sum over c of rate^6, measured) * 0.896 * 0.85 = 22.6.   Ratio 1.2 +- 0.25.
- K = 12 (7 generic shifts), y in [2e10, 2.27e10): 1.35e7 survivors, 2 witnesses (both confirmed by
  verify396.py; n = 75940598706594618874 and 85632000789673910755, the second is even a 13-factor witness);
  model 4.9.  Together 29 found against 27.5 predicted, so the model is right within its noise (~25%).
- For K = 18 at n ~ 1.5e26:  p0 ~ 1.06e-3 * 0.108^11 * 0.67 * 0.88 ~ 1.5e-14 per candidate (s,c), 2 candidates per y.

## Stage 2 shared between the three c (v5, 22:03 UTC; kept as c396-tools/pent396_v5_reference.c)
- Same stage 1 as v3. Stage 2 now shares work between the three candidates c = 0,1,2 of one s: their 11 generic
  shifts are 11 of the same 13 integers n0 - i, and 9 integers are common to all three, so one prime cofactor
  above sqrt(2n) in a common integer kills all three at once; factorizations are done once per integer and the
  carry test is done per c.
- Validation of v5: K=6 list on y in [3e5,1.3e6) identical to brute force (113); K=9 list on y in [2e10,2.02e10)
  identical to v3 (234 witnesses, all counters equal); K=18 counters on two ranges identical to v3.
- CPU time for 4e7 y (K=18): 1.4 s at y = 1e11 (35 ns per y), 2.4-2.75 s at y = 3e13 (60-69 ns per y, segment 2^19).
- Reference versions and the validation scripts are in c396-tools/ (v1, v2, v3 sources, bf.py, st1check.py,
  fac.py, mc1.c, launch.sh, worker.sh, coverage.sh, early logs).

## Cost summary and hardware answer
- One expected witness needs y up to ~3e13..4.5e13 (2 candidates per y, p0 ~ 1.1e-14 .. 1.5e-14):
  about 1.7e6 .. 2.7e6 core-seconds on this VM with v5 (20-30 core-days).  This session: ~1.5e4 core-seconds,
  i.e. a chance below 1%.  Two cores left running at nice 15 give roughly 5-8% per day.
- A desktop with a modern 8-core/16-thread CPU (each core ~2-2.5x a vCPU of this VM, 16 threads ~ 10 cores):
  about 3e8..4e8 y per second => 3e13 y in ~1 day, 4.5e13 y in ~1.5 days.  So roughly one expected witness per
  1-1.5 days (63% chance by then, ~95% within 3-4.5 days).  Estimate, not measured on such hardware.
- RTX 3080: not useful for this program. The work is a segmented sieve with data-dependent branches plus
  128-bit modular arithmetic on rare survivors; a CUDA sieve would have to be written from scratch.
  More CPU threads help linearly (the search is embarrassingly parallel: one process per thread).
- The witness would be near n ~ 1e26, far above the (unknown) least one: fine for the Lean step, only an upper
  bound for OEIS A375077 a(17).

## Ideas tried and their measured or computed gains (summary)
- Pentagonal conic (7 split shifts): the only real gain. Per-candidate success ~1.5e-14 against ~6e-18 for a
  random n (0.2 * 0.121^18): about 2500x in probability; ~500-1000x in cost after the more expensive test.
- More split shifts from one conic: impossible (7 squares is the maximum in an 18-term progression; cx).
- Two conics at once: Pell equation, only ~50 solutions per orbit below 1e30; success per solution ~3e-11. Dead.
- Polynomials of two variables: by Stein's theorem a non-composite F(u,v) of degree d has at most d-1
  reducible fibres F = i, so 18 split shifts need degree >= 19. Dead.
- Quartic sub-families n = P(h(x)) (extra shifts split over Q(sqrt D) when h(x) - rho factors): at most ~2 extra
  split shifts (pairs of collisions exist, e.g. u^2 + D/u^2 = 1633/36 for D = 97 (u = 3/2) and D = 337 (u = 6));
  n ~ x^4 makes the generic shifts untestable (150-bit numbers with 75-bit prime factors) long before enough
  candidates exist. Dead.  Same for t = P(x) - 3, which splits 6 of the 14 factors again (stage-1 rate would
  rise maybe 50x but only ~4e6 candidates fit below n = 1e27).
- Congruence conditioning / CRT / special-q: a forced divisor of total size Q raises the success probability only
  like Q^(3.26/ln n) (Q^0.057 at n = 1e25) while thinning the candidates by Q. Dead.
- Choosing classes of s mod 12: class 11 has 2.2x the average stage-1 rate, class 5 only 0.36x, but the sieve
  (27% of the time) cannot skip them; net gain < 1.1x. Not used.
- Triangular family on the same sieve (cx): +57% yield for roughly +100% time with the present stage 2. Not used.
- Balog-Wooley binomial construction: needs 17 pairwise coprime exponents (n with ~1e21 digits). Dead.

## Current program: pent396.c (v6, 22:09 UTC) -- this is the one to use
- v5 plus a bucketed sieve: strides above the segment length are kept in a ring of per-segment buckets (each item
  is touched once per hit instead of once per segment), and segments carry their last 19 entries over instead of
  re-sieving an overlap. A fresh range now starts 19 below y_start, so consecutive ranges leave no gap in s.
- Validation of v6: K=6 witness list identical to brute force (113); stage-1 survivor sets identical to the exact
  Python computation at y = 1e7 (134) and y = 3e13 (43); K=18 counters identical to v5 on three ranges and two
  segment sizes; splitting a range in two, and resuming from a checkpoint, give exactly the same totals.
- CPU time for 4e7 y, K=18, segment 2^16 (noisy, machine shared): 1.3-1.6 s at y = 1e11 (33-40 ns per y),
  2.0-2.1 s at y = 3e13 (about 50 ns per y; v5 needed 62-66).
- With v6 one expected witness costs about 1.3e6 .. 2e6 core-seconds on this VM (15-23 core-days); on a 16-thread
  desktop (estimated 25x one vCPU of this VM in total) about 15-22 hours, 95% chance within ~3 days.
- The whole pentagonal range below the start of the main runs, y in [981, 3.4e8) (n below 1.9e16), was also
  scanned with v6: no witness (as expected from the minimality of the known 17-factor record).

## Desktop quick-start (for the owner's machine; Linux or WSL2 on Windows, gcc needed)
- Needs gcc on x86-64 (uses unsigned __int128 and 80-bit long double; MSVC will not build it).
  Copy pent396.c and c396-tools/launch.sh into one folder, then:
    gcc -O3 -march=native -o pent396 pent396.c -lm
    ./launch.sh 16 10000000000000 20000000000 2500     # 16 = number of hardware threads; y from 1e13 to 6e13
  This range holds about 1.6 expected witnesses (3.3e-14 per y). The cloud workers here continue upward from
  1.8e11 in chunks C0..C199 (up to 8.2e12, about 5e12 per day on two cores), so the two do not overlap.
  Memory: ~10 MB per process. Segment size (last argument of the binary, default 2^16) hardly matters with v6
  (2^14..2^17 measured within noise here).
- Progress: tail -n 1 L*.log ; witnesses: cat L*.wit  (a line "WITNESS K=18 s=... c=... n=...").
- Check a witness independently: python3 verify396.py N 18  (pure Python, a few seconds).
- Expected: one witness per roughly 15-22 hours of a 16-thread desktop CPU (estimate from this VM's measured rate,
  assuming 16 threads ~ 25 vCPUs of this VM). It is a Poisson process: 37% chance of nothing after the expected time.
- The GPU is not used.
