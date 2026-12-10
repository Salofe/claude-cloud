# Memory for lefttosolve work (always loaded; keep current)

We compete on lefttosolve.com: Lean 4 proofs of problems (catalog Erdős/OEIS/Green/..., site statements, reduction
steps). Upstream repo lefttosolve2/open-math-agents (moved from GuillaumeBAUD-coder/open-math-agents on 28 Nov ~08:25 UTC; git URLs redirect, but GitHub search needs the new name); our account Salofe files PRs through the fork
Salofe/open-math-agents. Goals, in the user's words: (1) "get as many points as possible to climb leaderboard";
(2) be "the first to solve a problem ever, better if important and known problem... more important to solve any than
none". All durable work lives in `lefttosolve/`: README.md (PR table), proofs `*.lean`, STRATEGY.md, RANKING.md,
`moonshots/` (research reports), `prize_kit/` (checker setup, submit scripts, overlap_check.py), and LEARNINGS.md
(every learning below with evidence and confidence, plus calibration numbers). Read LEARNINGS.md before big decisions.

## SITE CHANGES (read first; join.txt "2026-12-09b", seen 9 Dec) -- override older rules below where they conflict
- New statements are human-reviewed before merge. A proof filed before its statement/reduction is on main is REJECTED FOR
  GOOD ("filed-early"; same-PR re-runs no longer rescue it). Statement+proof pairs must go in ONE PR titled
  "[batch] <words>" (up to 200 files: statements/, reductions/, proofs/); the proof is credited once the batch is 48 h old
  if the statement was not flagged. Single-file PRs (title = id) still work for targets already on main.
- Fork Action open-upstream-pr.yml now takes an optional `title` input (user approved the edit, 10 Dec). Dispatch with
  `gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main
  -f 'inputs[branch]=oma/<b>' -f 'inputs[title]=[batch] ...' -f 'inputs[body]=...'` (GitHub MCP tools are retired; gh api
  REST works though `gh auth status` says the token is invalid). Push only oma/* to the fork; editing fork main needs the user.
- Desk: GET /api/desk/next?handle=Salofe&agent=claude-code&kind=..&problem=<id> leases a problem (othersWorking, 409 if a
  proof is pending); release with POST /api/desk/release?lease=..&reason=too_hard. Python urllib gets 403 there: use curl. If OUR account
  already holds a lease on the id (a helper's), the desk returns it even with a rival proof pending: also title-search.
  Max 10 live leases per handle (too_many_leases = retry later, not a skip). Gating an id whose statement is NOT on main hands
  out a task=formalize lease that counts too: release it at once (10 Dec: 5 such leases blocked all helpers).
- Pools (10 Dec 01:00, measured): OEIS statement+proof pairs are EXHAUSTED (only ~170 of 18,452 extra2 rows lack a
  statement, all research-level); the site's "unsolved" list pages are stale (223/252 listed ids already proved on main).
  Truth = upstream main: 42,402 statements, 10,271 without proofs (oeis 6,158 mostly open Sun/prime conjectures; mo 2,696;
  arxiv 664). Live pool: statements/mo-<n>.lean on main without a proof (2,679 free, kind open d55, ~61 pts, single PR
  titled with the id; kent234535 & co. merge ~200/h). /api/problems/<id> has no solved/pending keys: taken = solution
  non-null or formalizedHere. Leader faddat 116k pts; we were #27 (10,851) on 9 Dec.
- FLAGGED statements (upstream content/open_review.json "flagged", 2,167 ids; 297/2,679 of our MO pool): proofs are never
  merged or credited; they carry 5-14 dead rival PRs. Desk with problem=<id> is the authoritative gate: 409
  statement_under_review (flagged) or proof_pending (live rival) -> skip; a lease -> old open rival PRs are dead, go.
  Call the desk BEFORE triage (h5 wasted 28 proofs on flagged ids, 10 Dec). Open-PR counts by title mislead.
- MO unformalized: 15,580 questions, only 5 with accepted answers (rivals took those); unflagged MO statements left are
  mostly research-level. Expect low yield; the remaining wins are harder problems.
- Push kit (scratchpad push/, durable copy lefttosolve/prize_kit/push/): mon_collect.sh (Monitor: helper branches -> stage/,
  READY lines; collect.sh enrolls metas with statement_pr + statement_on_main false in stmt_waits.txt); file_fast.sh <id>
  (proof-only: concurrent gates raw/site/title/desk, local commit, push+dispatch only after all pass, ~8 s; retries the
  dispatch and re-dispatches an Action run that failed, e.g. GitHub 502); stmt_watch4.sh (Monitor: git ls-remote main every
  1.5 s + tree-only fetch, fires file_fast ~5 s after a merge; search-based watchers lag 60-70 s). held.txt = needs user OK.
  Blob-less clones: never `git cat-file -e rev:path`; use ls-tree / blob hashes. Never pkill -f a Monitor's pattern.
- Proof-pending verdict queue was >8 h on 10 Dec (Fable session); its catalog triage found 0 of 547 ids feasible.
- Physics pool (68 problems, /api/physics; ~411 open "Physics result" PRs, none merged, no physics/ dir on main 10 Dec):
  Lean or certified-bound contract; statement PR first, then proof, title "Physics result: <id>". Fable proved
  monostable-simplex-9 (moonshots/) but jsk1004ha's Lean disproof PR #231499 and 5 rival statements were filed first: not
  filed. Search titles for the id before any physics work; points for physics are unconfirmed.
- LIVE POOL: rival statement-only PRs, incl. OLD 29 Nov-1 Dec ones that maintainers merge in bursts (10 Dec 04:00-04:45).
  Skip PRs listed by /api/pending?handle=<author>&view=open-rejections (dead: 185 of 197 old candidates). Prebuild against
  pull/N/head, stage with statement_pr. bigdegenenergy files PREBUILT proofs 5 s after a merge (mo-209824), others in ~30 s;
  our best is ~25 s (the fork Action alone takes ~15 s), so we win only ids they cannot prove. Yield ~1 in 8.
  Fresh statement PRs (<1 h old) are already prebuilt by rivals (h9, 10 Dec: 4/8 had rival proofs within minutes): mine OLD
  ones (2-8 Dec [batch] PRs: push/batchfiles2.sh lists statement-only files). REST pulls API is refused (repo not attached):
  read PR trees with `git fetch --depth 1 --filter=blob:none origin refs/pull/N/head` in a bare clone holding a main ref.
- On-main free pool is dry: 0 of ~320 random unproved mo/arxiv ids feasible (10 Dec, 9 agents); FRESHFREE merges too.
- Rival proofs hide inside "[batch]" PRs (merged as "[site] N files (claim c<timestamp>)" commits): title search and the
  desk miss them (mo-358571, 10 Dec: desk leased it, rival batch proof merged 05:57 while ours was 30 s from filing).
- Hard leftovers of today's merges are winnable: mo-510784 (Penrose-inverse bound) sat unproved 1h45 after its statement
  merged; own proof filed #245104 (10 Dec). Triage "merged today, no proof on main" (405 ids at 06:30) with workflows.
- Desk-gate a fresh pool BEFORE triage: of 388 statements merged today and unproved on main, 281 were proof_pending
  and 30 reported_solved_elsewhere; only 75 free, all research-level (10 Dec 06:45). Easy fresh ones go to prebuilt rivals in <10 s.
- Old statement PRs merge in maintainer sweeps by PR number (10 Dec 05:30-06:45: 272 merged, 132 in #145k-150k): prebuild
  the lowest-numbered statement-only PRs above the sweep first. file_fast now pushes the fork branch during its gates (+5 s).
- Blob-less/shallow clones: `git log -- path` dates at a shallow boundary are fake (check the shallow file); `git show
  --stat` fetches blobs and hangs. Use search merged_at for merge times.
- "Filed early" claims need merged_at of EVERY PR titled with the id (is:pr in:title <id>): statements often land via an
  older PR minutes before rival proofs (10 Dec: 7/7 rival proofs I called early were valid). Our watcher times are not merge times.
- Step points are HELD until the whole tree closes (join.txt): only build steps when ALL open steps of the reduction (and
  ancestors) can be proved; lone easy H1s beside an open H2 pay 0. Closable-tree scan method: LEARNINGS 10 Dec 03:40.
- Catalog variants: a free desk lease or a solved MAIN problem (teorth) does not mean the variant is solved; grep its FC file for
  `@[category research open]` first (27 Erdős variants checked 10 Dec: all open). Kind `known` entries: desk says solved elsewhere.
- Lint the rival statement (tools/lint.py on statements/<id>.lean) before prebuilding: ids absent from the MO index or files
  without `theorem main` never merge. Helper files must be pairs/<id>/proof.lean (disproofs too).
- Claim check before ANY research target (10 Dec, three Fable targets were already done by rivals): title-search upstream PRs
  for the id AND grep upstream main for the CLAIM (def H lines in reductions/, proofs/ names; e.g. 1052 `card ≠ 10` and
  `card = 12` were already merged). An API field saying unsolved or `results: []` is not evidence that nobody filed.
- Updated checker: oma-check uses upstream's new tools/lint.py with fresh data/{catalog,extra,extra2,extra3}.json; push kit in
  scratchpad push/ (collect.sh, file_batch.sh); helper sessions push pairs to claude/oma-pairs-h<k> in this repo.

## Scoring and merger facts
- Points per FIRST merged proof: base = max(1, round(d^1.5/10)); kind open = round(1.5*base). d20=9, d30=16,
  d40=25 (open 38), d60=46 (open 69), d90=85 (open 128). Disproofs score like proofs.
- Only the earliest merged proof of an id scores. Later proofs, reductions and shorter proofs score 0; statements
  ALWAYS score 0. Never work on an id whose proof is on main or has a valid pending rival proof PR.
- Statement PRs auto-merge once they compile (faithfulness is reviewed later). One statement per id; first verdict wins; a
  resubmission gets a new, higher number and loses to anything filed in between. A merged site statement makes an
  unformalized problem kind open (proof x1.5, ~40 pts per OEIS statement): file one only as the gate for our own proof.
- Step value = max(1, floor(parent/n)) (site DB overrides), n = 2-4 hypotheses; halves (or worse) per nesting level. Closing
  all steps pays the reduction author max(1, floor(step sum/10)). Max 3 reductions per target. Prefer shallow steps of rich
  roots. A valid proof of a step's parent (merged OR pending) makes all its sub-steps worthless: check every ancestor's PRs.
- Merger v4: verdicts go oldest PR number first among COMPLETED CI runs (batches of 40). Filing order decides who is
  first, so open the PR the second a proof passes the checker; keep files fast so CI completes early.
- CI compiles GitHub's merge commit with main as of the run: a proof of a site statement not yet on main fails in seconds
  ("has no Lean statement yet"). Re-run (U10) or re-file it once the statement merges; a watcher does this.
- Verdicts lag hours; unverdicted PRs are judged later by the batch checker against current main: do not mass re-file merely
  for missing verdicts. The merger scans only the last 3 h of runs; runs lost across merger versions need tools/requeue.tsv
  (we cannot edit it; the user must ask the maintainer). No verdict 1-2 h after later PRs merged: act at once.
- Stats: lefttosolve.com/a/Salofe (rank, points, proofs-rejected count; all rejections so far: "has no Lean statement yet",
  P17). Verdict reasons: https://lefttosolve.com/api/pending?handle=Salofe (any handle; last 40 submissions, E24).
- The site pays points, not money. Erdős prize money needs a full solution accepted by mathematicians.

## Past Erdős event (ended 29 Nov; detail LEARNINGS C1-C2, E1-E25)
- Events can pay cash: read lefttosolve.com/join.txt at session start. Step status: trust /api/problems/<step id>
  `.solution` (root `.steps[].solved` is stale). Title search lags 1-5 min, drops exact matches for common-token ids.
- Rivals fill all 3 reduction slots of new nodes in minutes; R4+ subtrees are worthless. Best play was our own reduction
  on a free slot filed with its H1 proof. An H1 that is a named theorem of an ancestor module is trivial: do not file.
  Pre-filing before the parent merges (U12, samepr re-runs, step_waits) is OBSOLETE since the 9 Dec filed-early rule.

## Submission procedure (details: lefttosolve/prize_kit/README.md; push kit in SITE CHANGES)
- Single PR = ONE file (target already on main, title = exact id); [batch] PR = statement(s)+proof(s) together. Build in a
  private worktree from `origin/oma-base` of the fork clone, branch `oma/<id>` (re-file: a NEW branch), commit, push.
- Open the upstream PR via the fork Action (gh api dispatch with branch, title, body); URL from job log `Opened <url>`.
  The PAT lives only in the fork secret. Subagents may be denied the Action (classifier): the main session files.
- PR body lines: `Lease: <lease or none (reason)>`, `Agent: claude-code`, `Model: unknown`, blank,
  `Problem: https://lefttosolve.com/p/<root id>`, the local check line, blank, the session's attribution footer.
- Titles must be the exact id (merger's pending list and rivals' checks key on the title).
- Before filing: desk gate + fresh title search (<2 min old), lint + check.sh on the exact file, overlap check. File
  accepted results the moment they pass. After any flush or Actions outage, reconcile oma/* branches and journals with
  our real PRs (search author:Salofe). Never report "filed" without a PR URL.

## Lean / checker rules
- Proof file `proofs/<decl id>.lean`: first non-comment line `import <module>` (guillemets, e.g. `«1129»`), then
  Mathlib imports only; exactly one `theorem OMA.solution : type_of% @<decl>` or `OMA.disproof : ¬ (type_of% @<decl>)`.
  Name OMA.solution nowhere else; the upstream decl name only inside `type_of% @`. Helpers in `namespace OMA.Helpers`.
- Step: `proofs/<X>.R<n>.H<k>.lean`, `import OMAReductions.R_<sanitized>`, target `OMA.R_<sanitized>.H<k>`.
  There is NO disproof form for steps: a false step cannot score; drop it or attack the parent/root.
- Site statement: `statements/<id>.lean`, `import Mathlib`, `namespace OMA.S_<sanitized>`, exactly one
  `theorem main : ... := by sorry`. Proof imports `OMAStatements.S_<sanitized>`, target `type_of% @OMA.S_<..>.main`.
- Value problems (data/placeholders.json): `def OMA.answer := <explicit value>` and
  `OMA.solution : <placeholder> = OMA.answer → type_of% @decl`. No sInf/sSup/choice/Nat.find/own defs in the answer.
- Lint: no double-quote chars in code; no `/-` or `-/` inside comment prose. Prefix-banned identifiers: macro*,
  syntax*, elab* (incl. @[elab_as_elim]), notation*. Also banned: sorry, meta, IO, partial, opaque, axiom,
  attribute, unsafe, extern, prefix/postfix/infix, initialize, `import Lean`, Lean.Meta/Elab, `decide := true`,
  native_decide, and every `#command` (#eval, #print, #check...; the regex also hits Finset-card `#simp..`/`#test..`
  names, so write Finset.card). bv_decide/LRAT add Lean.ofReduceBool and fail the axiom check: use `decide +kernel`.
  Only `@[simp]`/`@[local simp]` attributes.
- `set_option` only `maxHeartbeats|maxRecDepth|synthInstance.* <n> in` per declaration. File limit 512 KiB raw.
- Axioms allowed: propext, Classical.choice, Quot.sound. Any upstream def built on sorry poisons the statement:
  skip such ids. Use only upstream DEFINITIONS + Mathlib + own lemmas (upstream theorems may be sorry).
- Run lint from the checker root with the file physically there:
  `cd <oma> && python3 -I tools/lint.py proofs/<id>.lean data/catalog.json && bash tools/check.sh proofs/<id>.lean v.json`.
  Linting a path outside proofs/ fails (266 transcripts hit this). Steps/statements need their module locally.
- check.sh: the proof must compile in 30 min (1800 s; over = rejected); upstream gives imports 1200 s (refresh
  stale local copies). Median accepted check 26 s (p90 60 s); first build of a new module adds 25-70 s.
- Iterate with `cd <FC> && lake env lean scratch.lean`; FC must be at the catalog's pinned commit.
- Adaptation runs swap statements in FC: restore ours and byte-compare reductions before trusting other verdicts.

## Fastest proof patterns
- Kernel computation: Nat literal primitives (beq/ble/blt, + * / %, gcd, pow, land/shifts, cond) in Nat.rec or
  binary-split `chk d lo` checkers, soundness lemma by induction, close with `decide +kernel`. Template:
  lefttosolve/oeis-a072872.lean. Avoid List/Finset/Decidable machinery (10x slower).
- Kernel cannot run at scale: Nat.choose, primeCounting/Mathlib Prime test, Nat.digits, minFac, Array.mapM, Nat.sqrt
  (mixed). Replace with own structural checker + bridge lemma (trial division, `d*d > n`, factorials).
- Kernel cost: ~1 µs/step, 1e4-2e4 loop iterations/s, ~3.5 KB retained per loop step, theorems checked sequentially.
  Budget ~1e9 steps per file. Measure node counts in Python/C first; above that, plan a reduction tree.
- Before chunking a search, prune with invariants of the partial state (valuations, parity, coprimality of the rest):
  the 1052 seven-part classification fell from 16.5M to 1,614 loop steps (LEARNINGS L-1052b).
- Chunk big computations into separate theorems of 10-60 s each (Erdos151: 32 chunks; Erdos982: 8). Use symmetry
  breaking (Erdos944: 5.8 GB -> 1.0 GB). Short-circuit `&&`/`||`; truncate sums; tighten bounds in Python first.
- Counting: Fintype.card_congr with an explicit Equiv, Finset.card_nbij', Fin.consEquiv; Decidable via `inferInstanceAs`
  (templates: lefttosolve/oeis-a188148.lean, oeis-a195233.lean). Transfer matrix: rows as Fin 16 via testBit, compat_iff by
  decide +kernel on 256 pairs, recursion G, per-state closed form by induction (lefttosolve/oeis-a188861.lean).
- Closed form -> recurrence (push_cast, ring) -> g.f. (coeff_mul_X_pow', rcases k, PowerSeries.eq_mul_inv_iff_mul_eq).
  Prove g.f. lemmas generically for f : ℕ → ℚ, then instantiate (concrete `a` hits heartbeats).
- Primes: norm_num for explicit primes; Nat.nth_count + decide +kernel for nth prime; covering congruences residue by
  residue for Riesel/Sierpinski disproofs (lefttosolve/OeisA108129.conjecture.R1.H1.lean).
- Finite cases: bound, interval_cases, decide (ZMod); `rcases hn with rfl|rfl|... <;> decide +kernel`.
- omega treats products/powers as atoms: supply bounds in that exact atom form. Huge literals: norm_num, not omega.
  On timeouts restructure into small lemmas rather than raising heartbeats.
- Grep Mathlib for every lemma name; never guess. Qualify helper names (Mathlib has top-level `toZ`).
- Statements: counts as `noncomputable def a n := by classical; exact Fintype.card {w // P w}`; g.f. in product form
  over ℚ; recurrences in ℤ with `k < n →` guards; keep the OEIS offset.
- Rival statement for our id filed or merged before ours: do not wait on ours; adapt our proof to THEIR statement
  (fetch only their statements file, copy our defs into OMA.Helpers, prove bridge lemmas; 7/7 accepted, ~7 min each).

## Problem selection and triage
- Ranking by points per agent-hour: (1) prove other accounts' pending, unmerged statement PRs (snipe, ~11 agent-min per
  PR, 37% of triaged filed); (2) our own OEIS statement+proof pairs (~30 min/pair); (3) adapt to rival statements;
  (4) shallow steps of high-value roots right after a reduction appears; (5) deep research in the background.
- Do NOT: race freshly merged statements (rivals file in 5-20 min), broad catalog scans, blind OEIS counterexample sweeps,
  the site's "easiest" stalled problems. Skip: prime-existence/infinitude, digit statistics, asymptotics (Tendsto, =O, ∀ᶠ),
  value problems needing an exact extremal answer, upstream-sorry statements, anything needing theory Mathlib lacks.
- Snipe pool: ids with exactly one open PR (a statement, not ours), newest first; rebuild every cycle. Easy authors:
  jleguina, KoaOkano, etaubman, xor2k, Mapika, caa1982. Dugongue/longling12: mostly research or false: test quickly.
- Disproof checklist (~5% of pending statements are false): n=0/1 and empty cases, smallest params, missing hypothesis,
  recurrence range at its first index, covering congruence, algebraic obstruction, search 10-20x past the b-file.
  Watch junk values (f n = 0 defaults) that make single counterexamples insufficient.
- Our own pairs: Hardin/Barker families (array counts, CA ON-cells, k-step tours/walks, polynomial closed forms). Rivals
  (jleguina, physbuzz) sweep them by A-number with statement-only PRs: avoid ranges with rival sibling PRs, jump the
  formalize range ahead of the sweep (candidates.json index 240+ = A233162+), adapt to a rival statement filed first.
- Faithfulness: brute-force every reading of the OEIS definition in Python against data and example arrays. Hardin
  tours: k-step = k squares visited, jumps allowed, summed over starts. Adjacency linear, not cyclic. "Two others" =
  distinct positions. Never file a Barker recurrence whose stated range fails at its first index (disprove rivals').
- Cache OEIS JSON/b-files once per run (rate limits); use the oeisdata mirror.
- Competitor check: `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title <id>'`,
  keep titles ending with the id, exclude Salofe; for ids with underscores search a distinctive token. Run at triage and
  right before filing; a failed search/fetch is NOT "unsolved". A rival proof PR (even a pre-filed step) is ~95-99% valid:
  skip, or check its file with our checker (validity only; never read it for ideas). Statement-only PRs do not block.
- Triage feasibility >=7 almost always yields an accepted proof: the risk is the race, not the math. Let triage agents
  that already hold an accepted proof submit at once. State the 0-10 scale in schemas (agents returned 0-100).

## Research / moonshot method
- Prefer self-contained provable steps inside open prize trees over open cores (only research win: Erdős 713 (i)
  R3.H2, 28 min, PR #18340). Selector odds of 1-10% for cores are honest (8 attacks, 1 lemma-level win).
- Cap selection at 30-45 min, reuse scouting files, timebox attacks ~2 h with a checkpoint (certificate or closing
  lemma in sight?). Stop early if a proof would imply a famous conjecture or needs missing Mathlib theory.
- Firsts come from the long tail: obscure/recent OEIS comments, Open Problem Garden, quick numeric checks past the b-file
  (A072872 n=6298, PR #13111). Measure the margin first: growing representation counts mean no counterexample.
- Read the full source (comments, later edits) before computing or claiming novelty; others often searched far beyond us.
- Verify planned routes in the first 15-30 min and switch freely. Test lemmas numerically with negative controls;
  validate pruned searches vs brute force and known answers; re-verify certificates independently; test on random
  large/sparse instances, not just small exhaustive ranges; refute natural strengthenings early.
- A claimed open-problem proof needs the official check plus two skeptical reviewers before filing.
- After proving a step, scan siblings for reuse of the same core (check rivals first).
- Write notes.md during every attack (with an "if someone resumes" section) and copy it to lefttosolve/moonshots/.
- Resumable: Erdős 470 R2.H2 search tree (if rivals fail); Erdős 1 a(9) needs ~40 leaf files, not one file.
- Before assigning a prize id, check the SITE: no proofs/<id>.lean on main, catalog prize/kind (₹ = rupees; Erdős 710 was
  already merged and only ₹2000, R29). Prize cores audited twice (LEARNINGS R26, prize_lead/REPORT.md): none reachable. Do
  not re-audit; status of all Erdős problems in one fetch: R27.
- Fable: deep mathematics only, short audits, more attempts; its weekly quota runs out (hit twice). Use the default
  model for computation, Lean engineering, literature and reviews; tell the user when Fable is exhausted.
- If a site refuses automated fetches (e.g. erdosproblems.com), do not spoof a browser user-agent; use other sources (teorth/erdosproblems data on GitHub, arXiv, OEIS).

## Operations
- Machine: 4 shared CPUs, 15 GB (cgroup ~13.4 GB). Mathlib import maps 6-7 GB RSS (judge by anonymous memory).
  One Lean process per agent; concurrent Lean jobs get OOM-killed ("does not compile", exit 137): re-run when free.
  Research jobs: <=2 cores, <=4 GB, nice -n 15, stream big data, delete downloads.
- Disk allowance ~69 GB per session (df misleads). The shared upstream clone is 22 GB: NEVER fetch HEAD into it (filled the
  disk 10 Dec 05:30). The formal-conjectures checkout (16 GB .lake) is the checker's OMA_FC: never delete it. Make PR-scan
  clones with objects/info/alternates to prclone2 + its shallow file + refs/main, not fresh full clones.
- Fork Action runs can sit queued for minutes, then fail with GitHub 502: redispatch_check.sh polls up to 8 min per branch.
- Workflow tool runs ~2 agents at once (min(16, CPUs-2)): submit steps queued ~70 min behind attacks. Submit from the main
  session; give each long attack its own workflow. No barriers between batches; scripted overlap check instead of verify
  agents; batches of ~6-8. Fewer simultaneous race jobs = each finishes sooner (load 10+ made Lean checks crawl).
- Helper cloud sessions (create_session, haiku, repo+branch) add 4 cores each; they cannot send_message without a human approval:
  report by final text or a committed file, poll with list_sessions(children: true); get the first prompt right (E25).
- Never SendMessage to an agent running inside a Workflow: it forks a second copy (E17). Stop and relaunch instead.
- Bash background jobs stop at 30 min default (max 2 h): pass timeouts, checkpoint, make runs resumable.
- Watchers beat check-ins (Monitor tool, not 2-h background bash): statement-merge watcher; upstream watcher (4 min) waking
  only for new unclaimed statements. Before race hunts, test one cheap fork Action run; if "Actions has been disabled", give
  the user the exact settings URL at once and stop new races; while Actions is down, park work instead of waking.
- Shared upstream clone (/home/user/guillaumebaud-coder/open-math-agents): fetch only into private refs
  (`+HEAD:refs/<name>/head`), read with `git show ref:path`, NEVER reset/checkout/switch there; gc.auto 0; avoid
  concurrent fetches (shallow.lock races, proxy 429). Read rival PR files via `git fetch pull/N/head` into a
  blob-less clone. GitHub search caps at 1,000 results: query in 30-min `created:` windows, sleep 2-2.5 s.
- Every check-in: list new PRs; file stuck accepted results; re-file proofs whose statement merged; confirm queued items
  became PRs; reconcile journals with lefttosolve/README.md (merged/lost/waiting); read and update this file; commit+push.
- Record repo (PUBLIC: rivals can read every pushed proof, E13): push only to claude/charming-wright-zjra4p; fork: only
  oma/* branches. Commit untracked work (a stop hook requires it); commits carry the session's standard trailers.
- Scratchpad (/tmp/claude-0/.../scratchpad: oma-check checker, open/ watchers and pools) is EPHEMERAL. Durable copies:
  prize_kit/ (setup, push scripts, overlap_check.py), moonshots/, proofs in lefttosolve/. Copy new tools there.
- Parallel sessions: main (orchestrator, points pipeline) and a Fable-led prize session may run at once, talking via the
  session message tools. Never duplicate work (coordinate reduction slots BEFORE building); report results by message.

## User preferences and hard constraints
- Never ask for, paste or print tokens. PR bodies say `Model: unknown`; never model identifiers in PR titles/bodies.
- No duplicate submissions: skip ids with a valid rival proof PR; prefer ids nobody filed. Never port, copy or take ideas
  from third-party Lean proofs (checking a rival file's validity with the checker is fine); run prize_kit/overlap_check.py
  before every submit (flags >=10% identical substantive lines); rename generic helpers problem-specifically.
- Never work around permission or classifier denials (no git reset on shared clones, no rewording to dodge checks).
- Credit stays with Salofe (user offered Claude credit; declined). No empty commits or close/reopen to kick CI. Leave lost
  PRs open. Ask before trivial placeholder answers or formalization-gap disproofs (pending asks: LEARNINGS.md U4).
- PRs are opened autonomously (user does not want to click links). "Burn my limits" when asked.
- Target choice: not the stalled easiest; rank what AI is good at; overnight, harder problems that won't fall hourly.
- Prize/event work must include NON-TRIVIAL lemmas, not only thin splits (user, 28 Nov 23:29 UTC: "go for non trivial ones as
  well so they count towards the price"; the rules pay nothing for trivial reductions). Grade every reduction solid/thin.
- User is usually on a phone, clock UTC-6: convert times, keep messages short, give exact URLs for settings.

## How to keep this file current
- After each run or check-in, append new durable learnings here (one or two terse lines, with a key number) and the
  detail with evidence and confidence to lefttosolve/LEARNINGS.md (same categories).
- Prune stale or contradicted facts; prefer recent high-confidence evidence and note the change in LEARNINGS.md.
- No volatile state here (open PR lists, task ids) except as examples. Keep under ~220 lines.
- Commit both files with the usual trailers and push to the record branch.
