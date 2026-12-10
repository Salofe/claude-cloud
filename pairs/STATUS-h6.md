CHOSEN (hard targets, 03:15 UTC): h6=oeis-a146126; h6c1=oeis-a052281; h6c2=oeis-a333886; h6c3=oeis-a064709, oeis-a284815
# Helper h6 status (10 Dec 2026)

- 00:40 UTC: slice 600..747 of lefttosolve/push/candidates_all.json is exhausted: every id in it (in fact all
  but 1 of the 2,597 candidates) already has statements/<id>.lean on upstream main (fresh clone, 10 Dec 00:12 UTC),
  and the site shows them solved. Only 170 OEIS rows of data/extra2.json still lack a statement (mostly research).
- Unproved OEIS statements on main (6,157) are the hard residue; trivial ones already carry rival proof PRs
  (e.g. oeis-a016729: 2 open PRs + reported solved elsewhere; oeis-a188541: proof pending #241806).
- Plan: (1) finish a rival-PR scan of the 1,453 unproved OEIS statements that avoid primes/asymptotics and prove any
  free tractable one (proof-only: pairs/<id>/proof.lean, meta says statement_on_main); (2) else MathOverflow
  questions without a statement (data/extra3.json.gz, ~15k), taking MO ids with id % 6 == 5 to avoid other helpers.

## Progress (01:30 UTC)
- pairs/oeis-a121255: proof only (statement on main since 29 Nov). Accepted locally. Three older rival proof PRs
  (#140331, #164686, #195174) are valid under our checker but have sat with state "sent" and no verdict for 5-10 days;
  the desk does not list them as pending. File as a single-file PR (title oeis-a121255); it may still lose to them.
- pairs/oeis-a121254: statement + proof (batch pair). Model copied with attribution from the merged a121255 statement.
  Rival statement-only PR #192301 (camellia2026) defines a by the conjectured g.f. (circular).
- Triage notes: nearly every easy unproved statement is pending, flagged (content/open_review.json) or reported
  solved elsewhere; desk/next?problem=<id> is the reliable filter (proof_pending / statement_under_review).
- MO 314229 (oblong tilings) attempt recorded in lefttosolve/moonshots/mo-314229-oblongs/.

## Update ~03:00 UTC 10 Dec
- New prebuilt proofs for rivals' PENDING statements (file only after they merge):
  pairs/oeis-a324249 (bigdegenenergy #241160, finite Collatz check, accepted 16 s);
  pairs/oeis-a147638 (bigdegenenergy #241191) = formalization-gap DISPROOF (typo b=1701), needs user OK (U4).
- Pool facts: https://lefttosolve.com/api/solved (22 MB) lists every pending/credited proof; minus
  content/open_review.json flags leaves ~1,600 MO statements on main with no proof PR at all
  (bigdegenenergy/faddat are sweeping mo-* statements on main right now, ~47 pts each).
- Flagged statements (desk: statement_under_review) look free but are not: always desk-check first.

## Update ~02:55 UTC 10 Dec (user asked for more agents)
- Staged: mo-296700 (statement on main, READY TO FILE), mo-55423 (#237698), oeis-a171110 (#226863),
  oeis-a324249 (#241160); quirk disproofs needing approval: oeis-a147638 (#241191), mo-154533 (#225914).
- Swept with 21 read-only triage agents: all 1,603 unflagged MO-on-main ids w/o proof, 3,160 OEIS-on-main
  ids w/o proof, 49 unproved unassigned rival statements from 585 open PRs (7-10 Dec), all 715 easy_tags
  entries of mo_unformalized_answered.json (question + top answer via the StackExchange API). Yield: only
  the staged items above; everything else research-level, flagged (desk is authoritative: open_review.json
  misses many flags), proof_pending, or staged by another helper.
- Helpers h6c1..h6c3 (branches claude/oma-pairs-h6c1..3): slices exhausted; now watching NEW rival
  statement PRs (h6c1 single, h6c3 [batch]) and prebuilding proofs; h6c2 witness searches.
- 03:45 oe09 (h6): 0 buildable. a213687 provable but rival PRs (#241586 etc.). FORMALIZATION-GAP for the user:
  oeis-a212958 (pairCount permutes digits 0..base, one too many; as written false at base 2: 6 vs phi(1)+1 = 2;
  the intended reading holds for bases 2..9). a215658 vs A192579 sets look equal up to 3000 (claim likely false, unprovable).
- 04:00 oe10, oe11 (h6): 0 buildable. Report-only: oeis-a233515 likely GAP (formal set includes every Fibonacci prime,
  so finiteness would imply finitely many Fibonacci primes); oeis-a229088 is exactly "no odd multiperfect > 1" (open).
- 04:30 closable/slice3 share i%4==0 (h6): 0 closable. #32 a146123.R1 (count over 2^256 subsets for n<=16: needs
  transfer-matrix theory), #36 a373613.R1.H2 (= the open conjecture), #44 a395513.R1.H2 (density for all j),
  #8/#28 a261176 (lower bounds over all labelings of 23x23 grids), #20 a276465 (deep), others open/huge.
  slice3 steps dropped per main (step points held until the tree closes). Helpers h6c1..3 on shares 1..3.
- 04:55 oe62 hunt (h6): no hits; margins all growing (details in scratch hunt/oe62_results.txt, summary: a215642 min #D 1 at p=42337
  then grows; a219252 family only 77 fails to 9.9e7; a223174 family only 25,49 fail to 9.9e7; a211200 next record needs n~1e12).
- 05:10 oe61 hunt (h6): one genuine HIT, oeis-a173419 (p = 3359 reachable in 7 ops, 3358 needs 8; also 4909, 83537;
  82 bad primes < 1e8 at depth 8), but two rival OMA.disproof PRs already exist (#131380 DavidZag 30 Nov, #242528
  bigdegenenergy, desk proof_pending): not built. Other oe61 margins in scratch hunt/oe61w (none thin enough).
- 05:50 prebuild list from main (my 5 ids): mo-256996 #154340 BUILT (accepted, staged); mo-225732 #147149 no statements/
  file in PR (skip); mo-212296 #158129 infeasible (general greedy construction for all b); mo-273536 #160116 infeasible
  in 45 min (4-part canonical-correlation + subset-sum reduction theorem); mo-102188 #162363 infeasible (limit law in
  distribution for a random insertion/deletion process). Other 6 ids with h6c3.
- 06:00 on-main list from main (45 ids, split 4 ways). Mine (12): mo-475748, mo-470827, mo-394457, mo-358002,
  arxiv-2005.01272, arxiv-2408.10728, mo-513379, mo-273412, mo-424343, mo-385747, mo-315804, mo-289562: all research-level
  (no leases taken). h6c3's 11: none feasible (see STATUS-h6c3). h6c1/h6c2 in progress.
- 06:35 cx hunt (main list, my 2): mo-437635: no counterexample q <= 2e7 (y=1 alone fails only for 13 primes, last 7549,
  all fixed with y=2,3; margin grows), open (needs prime values of q - x^2). mo-185469: no Lucas value +-L_{6n+1}, +-L_{6n+5}
  (n up to L_41) represented with |z| <= 3000; other direction not finitely refutable. No leases taken.
- 06:50 cx batch 2: mo-113783 (bounded order of finite groups generated by 3 class transpositions): not finitely refutable (needs an unbounded family), proof research-level; lease released.
- 07:05 old-SirMacke list (my 2): mo-295013 (#236458) needs the Jordan curve theorem for theta graphs (not in Mathlib):
  skipped. mo-29107 (#235697): older rival batch #225377 (shubhamphal) contains statement AND proof: skipped.
  h6c1: mo-151545, mo-149138; h6c3: mo-105046, oeis-a337065 (pending).
- 07:40 window 2026-12-02 00:00-06:00 (h6): 569 open PRs listed (4 of 12 half-hour slices lost to the shared search
  rate limit), 146 single-id candidates after exclude_ids, 0 statement-only (all were proof PRs for statements already on
  main or carried their own proof). Staged 0. Helpers: 06-12 h6c1, 12-18 h6c2, 18-24 h6c3.

## AndrewG179 1-Dec slice (main 06:40) — h6 results, 06:43-07:01 UTC
All checked with check.sh against the rival statement (copied locally), overlap OK, title search showed only the AG statement PR.
- Proofs: mo-304746, mo-272126, mo-177671, mo-219929, mo-117083, mo-314276, mo-157728, mo-341709, mo-132401,
  mo-85821, mo-246829, mo-220233, mo-470507, mo-396536, mo-446913.
- Disproofs: mo-372983 (genuine), mo-466125 (POSSIBLE GAP: only det-1 right-invariance assumed; n=2,k=1, span{det}).
- Not built: mo-304096 (3D Pascal closure; numerically true, heavy proof). mo-218026 (gap, h6c1 notes).
- Duplicates with helper branches (both own proofs): mo-85821 (h6c3), mo-246829, mo-220233, mo-446913 (h6c2).

## 1-Dec non-AG window (main 07:05)
- h5 had already enumerated this window (17 statement-only, rated <7). Re-triage found h5's ratings too low:
  mo-117472 (#164219 marcusbuffett) PROOF staged (homology of alternating row complexes, degree-0 iso).
- mo-204232 (#171011) handed to h6c2 (true copairing duality). mo-497272: part 1 general component count, skipped.
- mo-468032 (Bessel bound), mo-214358 (bad Laver liminf), mo-509688 (autoconvolution minimizer): research, skipped.
