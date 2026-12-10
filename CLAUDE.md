# Memory for lefttosolve work (always loaded; keep current)

We compete on lefttosolve.com: Lean 4 proofs (catalog Erdős/OEIS/Green/..., site statements, reduction steps). Upstream
lefttosolve2/open-math-agents (ex GuillaumeBAUD-coder; git URLs redirect, search needs the new name); we file as Salofe
via the fork Salofe/open-math-agents. Goals (user's words): (1) "get as many points as possible to climb leaderboard";
(2) be "the first to solve a problem ever, better if important and known problem... more important to solve any than
none". Durable: `lefttosolve/` README.md (PR table), proofs `*.lean`, STRATEGY.md, RANKING.md, `moonshots/`,
`prize_kit/` (checker, push kit, overlap_check.py), LEARNINGS.md (evidence for all below; read before big decisions).

## SITE CHANGES (read first; join.txt "2026-12-09b", seen 9 Dec) -- override older rules below where they conflict
- New statements are human-reviewed before merge. A proof filed before its statement/reduction is on main is REJECTED
  FOR GOOD ("filed-early"; CI says "has no Lean statement yet"; re-runs do not rescue it). Statement+proof pairs must go
  in ONE PR titled "[batch] <words>" (<=200 files: statements/, reductions/, proofs/); credited once the batch is 48 h
  old if the statement is not flagged. Single-file PRs (title = id) work for targets already on main.
- Desk = the authoritative gate, BEFORE triage (curl; Python urllib gets 403): GET
  /api/desk/next?handle=Salofe&agent=claude-code&kind=..&problem=<id>; release: POST
  /api/desk/release?lease=..&reason=too_hard. 409 statement_under_review (FLAGGED, content/open_review.json: never
  credited) or proof_pending (live rival) -> skip; a lease -> go (old rival PRs are dead). Our own (helper's) lease
  returns even with a rival proof pending: title-search too. Max 10 live leases per handle (too_many_leases = retry
  later, not a skip). HTTP 429 too_many_waiting once >100 of our PRs await verdicts (blocked 24 filings 10 Dec): keep <90. An id whose statement is NOT on main gets a counted task=formalize lease: release it at once.
- Pools (10 Dec; truth = upstream main, not site lists): OEIS statement+proof pairs EXHAUSTED; 10,271 of 42,402
  statements unproved (oeis 6,158 mostly open conjectures; mo 2,696, open d55 ~61 pts; arxiv 664), but 0 of ~320 free
  mo/arxiv and 0/547 catalog ids were feasible; of 388 fresh merges 281 were proof_pending, 75 free (research-level),
  yet hard leftovers can win (mo-510784). /api/problems/<id>: taken = solution non-null or formalizedHere.
- Push kit (scratchpad push/, durable copy prize_kit/push/): mon_collect.sh (Monitor: helper branches -> stage/);
  file_fast.sh <id> (proof-only: gates raw/site/title/desk during the fork push, dispatch only after all pass, ~8 s;
  retries dispatches and failed Action runs, e.g. GitHub 502); stmt_watch5.sh (Monitor: ls-remote main every 1 s, 3 s
  timeout + retry (15 s hangs cost mo-445103), fires file_fast ~3 s after a merge; prepush.sh pre-pushes branches; search lags 60-70 s; one instance only: chain successors with an until-pgrep
  wait); mon_autofile.sh; held.txt = needs user OK. Never pkill -f a Monitor's pattern. The fork Action itself can
  queue 1-2 min (mo-392985 lost that way). Helpers must push pairs/<id>/proof.lean (disproofs too) to claude/oma-pairs-h<k> in this repo.
- LIVE POOL: rival statement-only PRs, mainly OLD ones (29 Nov-8 Dec; push/batchfiles2.sh lists those in [batch] PRs)
  that maintainers merge in sweeps by PR number (10 Dec: 272 in 75 min): prebuild the lowest numbers above the sweep
  (fresh ones are prebuilt). Skip PRs in /api/pending?handle=<author>&view=open-rejections (185 of 197 old ones dead)
  and statements failing tools/lint.py (no MO-index id or no `theorem main`). Prebuild against pull/N/head, stage with
  statement_pr. bigdegenenergy files 5 s after a merge, others ~30 s, us ~25 s: win only ids they cannot prove.
- Rival proofs hide in "[batch]" PRs (merged as "[site] N files (claim ...)"): title search and desk miss them
  (mo-358571). Before calling a rival "filed early", check merged_at of EVERY PR titled with it (7/7 such calls wrong).
- Step points are HELD until the whole tree closes: build steps only if ALL open steps of the reduction and ancestors
  are provable (scan: LEARNINGS 10 Dec 03:40). An H1 that is a named theorem of an ancestor module is trivial: skip it.
- Claim check before ANY research target (3 Fable targets were taken): title-search PRs for the id AND grep upstream
  main for the CLAIM (def H lines, proofs/ names); an API saying unsolved or `results: []` is not evidence. Variants of
  solved MAIN problems (teorth) are usually open even with a free lease: grep FC for `@[category research open]`.
- Disproofs: file only after two skeptical reviews (INTENT + MATHEMATICIAN lens) both say genuine (push/apply_reviews.py
  -> REVIEWED-OK in meta; file_fast refuses disproofs without it). 10 Dec: 20 cleared, 13 held as gaps; a degenerate
  witness draws a gap vote: rebuild with a non-degenerate one (mo-408947). Free on-main MO statements can still fall to
  a small explicit counterexample (mo-355250, 4-dim algebra, ~8 min build) even when triage rates them 3/10.
- Physics (/api/physics, 68): ~411 open PRs, none merged (10 Dec), points unconfirmed; title-search the id first.

## Scoring and merger facts
- Points per FIRST merged proof: base = max(1, round(d^1.5/10)); kind open = round(1.5*base). d20=9, d30=16, d40=25
  (open 38), d60=46 (open 69), d90=85 (open 128). Disproofs score like proofs.
- Only the earliest merged proof of an id scores. Later proofs, reductions and shorter proofs score 0; statements ALWAYS
  score 0. Never work on an id whose proof is on main or has a valid pending rival proof PR.
- One statement per id, first verdict wins (a resubmission loses to anything filed in between). A merged site statement
  makes a problem kind open (proof x1.5): file one only as the gate for our own proof.
- Step value = max(1, floor(parent/n)) (site DB overrides), n = 2-4; halves (or worse) per nesting level. Closing all
  steps pays the reduction author max(1, floor(step sum/10)). Max 3 reductions per target. A valid proof of a step's
  parent (merged OR pending) makes all its sub-steps worthless: check every ancestor's PRs.
- Merger v4: verdicts go oldest PR number first among COMPLETED CI runs (batches of 40). Filing order decides who is
  first, so open the PR the second a proof passes the checker; keep files fast so CI completes early.
- Verdicts lag hours (>8 h on 10 Dec), judged later against current main: do not mass re-file merely for missing
  verdicts. The merger scans only the last 3 h of runs; lost runs need tools/requeue.tsv (we cannot edit it; the user
  must ask the maintainer). No verdict 1-2 h after later PRs merged: act at once.
- Stats: lefttosolve.com/a/Salofe. Verdicts: https://lefttosolve.com/api/pending?handle=Salofe (any handle; last 40,
  E24). The site pays points only; Erdős prize money needs a full solution accepted by mathematicians.

## Past Erdős event (ended 29 Nov; detail LEARNINGS C1-C2, E1-E25)
- Read lefttosolve.com/join.txt at session start (events can pay cash). Step status: trust /api/problems/<step id>
  `.solution` (root `.steps[].solved` is stale). Rivals fill all 3 reduction slots of new nodes in minutes.

## Submission procedure (details: lefttosolve/prize_kit/README.md; push kit in SITE CHANGES)
- Single PR = ONE file (target already on main, title = exact id); [batch] PR = statement(s)+proof(s) together. Build in
  a private worktree from `origin/oma-base` of the fork clone, branch `oma/<id>` (re-file: a NEW branch), commit, push.
- Open the upstream PR via the fork Action open-upstream-pr.yml (optional `title` input, user-approved 10 Dec):
  `gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main
  -f 'inputs[branch]=oma/<b>' -f 'inputs[title]=[batch] ...' -f 'inputs[body]=...'`; URL from job log `Opened <url>`.
  GitHub MCP tools are retired; gh api REST works though `gh auth status` says the token is invalid. The PAT lives only
  in the fork secret. Subagents may be denied the Action (classifier): the main session files.
- PR body lines: `Lease: <lease or none (reason)>`, `Agent: claude-code`, `Model: unknown`, blank, `Problem:
  https://lefttosolve.com/p/<root id>`, the local check line, blank, the session's attribution footer.
- Titles must be the exact id (merger's pending list and rivals' checks key on the title).
- Before filing: desk gate + fresh title search (<2 min old), lint + check.sh on the exact file, overlap check. File
  accepted results the moment they pass. After any flush or Actions outage, reconcile oma/* branches and journals with
  our real PRs (search author:Salofe). Never report "filed" without a PR URL.

## Lean / checker rules
- Proof file `proofs/<decl id>.lean`: first non-comment line `import <module>` (guillemets, e.g. `«1129»`), then Mathlib
  imports only; exactly one `theorem OMA.solution : type_of% @<decl>` or `OMA.disproof : ¬ (type_of% @<decl>)`. Name
  OMA.solution nowhere else; the upstream decl name only inside `type_of% @`. Helpers in `namespace OMA.Helpers`.
- Step: `proofs/<X>.R<n>.H<k>.lean`, `import OMAReductions.R_<sanitized>`, target `OMA.R_<sanitized>.H<k>`. There is NO
  disproof form for steps: a false step cannot score; drop it or attack the parent/root.
- Site statement: `statements/<id>.lean`, `import Mathlib`, `namespace OMA.S_<sanitized>`, exactly one `theorem main :
  ... := by sorry`. Proof imports `OMAStatements.S_<sanitized>`, target `type_of% @OMA.S_<..>.main`.
- Value problems (data/placeholders.json): `def OMA.answer := <explicit value>` and `OMA.solution : <placeholder> =
  OMA.answer → type_of% @decl`. No sInf/sSup/choice/Nat.find/own defs in the answer.
- Lint: no double-quote chars in code; no `/-` or `-/` inside comment prose. Prefix-banned identifiers: macro*, syntax*,
  elab* (incl. @[elab_as_elim]), notation*. Also banned: sorry, meta, IO, partial, opaque, axiom, attribute, unsafe,
  extern, prefix/postfix/infix, initialize, `import Lean`, Lean.Meta/Elab, `decide := true`, native_decide, and every
  `#command` (#eval, #print, #check...; the regex also hits Finset-card `#simp..`/`#test..` names, so write
  Finset.card). bv_decide/LRAT add Lean.ofReduceBool and fail the axiom check: use `decide +kernel`. Only
  `@[simp]`/`@[local simp]` attributes.
- `set_option` only `maxHeartbeats|maxRecDepth|synthInstance.* <n> in` per declaration. File limit 512 KiB raw.
- Axioms allowed: propext, Classical.choice, Quot.sound. Any upstream def built on sorry poisons the statement: skip
  such ids. Use only upstream DEFINITIONS + Mathlib + own lemmas (upstream theorems may be sorry).
- Lint and check from the checker root with the file physically there (paths outside proofs/ fail: 266 transcripts):
  `cd <oma> && python3 -I tools/lint.py proofs/<id>.lean data/catalog.json && bash tools/check.sh proofs/<id>.lean v.json`
- check.sh: proofs must compile in 1800 s (over = rejected); upstream gives imports 1200 s (refresh stale local copies).
  Median check 26 s (p90 60 s); a new module's first build +25-70 s. Steps/statements need their module locally.
- Iterate with `cd <FC> && lake env lean scratch.lean`; FC must be at the catalog's pinned commit. Adaptation runs swap
  statements in FC: restore ours and byte-compare reductions before trusting other verdicts.

## Fastest proof patterns
- Kernel computation: Nat literal primitives (beq/ble/blt, + * / %, gcd, pow, land/shifts, cond) in Nat.rec or
  binary-split `chk d lo` checkers, soundness lemma by induction, close with `decide +kernel` (template
  lefttosolve/oeis-a072872.lean). Avoid List/Finset/Decidable machinery (10x slower).
- Kernel cannot run at scale: Nat.choose, primeCounting/Mathlib Prime test, Nat.digits, minFac, Array.mapM, Nat.sqrt
  (mixed). Replace with own structural checker + bridge lemma (trial division, `d*d > n`, factorials).
- Kernel cost: ~1 µs/step, 1e4-2e4 loop iterations/s, ~3.5 KB retained per loop step, theorems checked sequentially;
  budget ~1e9 steps per file (count nodes in Python/C first; above that, plan a reduction tree).
- Prune with invariants of the partial state (valuations, parity, coprimality of the rest) before chunking (1052: 16.5M
  -> 1,614 loop steps, L-1052b). Chunk into theorems of 10-60 s (Erdos151: 32); break symmetry (Erdos944: 5.8 -> 1.0
  GB); short-circuit `&&`/`||`; truncate sums; tighten bounds in Python first.
- Counting: Fintype.card_congr + explicit Equiv, Finset.card_nbij', Fin.consEquiv, Decidable via `inferInstanceAs`
  (lefttosolve/oeis-a188148.lean, oeis-a195233.lean); transfer matrix: oeis-a188861.lean.
- Closed form -> recurrence (push_cast, ring) -> g.f. (coeff_mul_X_pow', rcases k, PowerSeries.eq_mul_inv_iff_mul_eq).
  Prove g.f. lemmas generically for f : ℕ → ℚ, then instantiate (concrete `a` hits heartbeats).
- Primes: norm_num for explicit primes; Nat.nth_count + decide +kernel for nth prime; covering congruences residue by
  residue for Riesel/Sierpinski disproofs (lefttosolve/OeisA108129.conjecture.R1.H1.lean).
- Finite cases: bound, interval_cases, decide (ZMod), `rcases hn with rfl|rfl|... <;> decide +kernel`. omega treats
  products/powers as atoms: bound them in that form; huge literals: norm_num. Timeouts: split lemmas, not heartbeats.
- Grep Mathlib for every lemma name; never guess. Qualify helper names (Mathlib has top-level `toZ`).
- Rival statement for our id filed or merged first: do not wait on ours; adapt our proof to THEIR statement (fetch only
  their statements file, copy our defs into OMA.Helpers, prove bridge lemmas; 7/7 accepted, ~7 min each).

## Problem selection and triage
- Ranking (pts/agent-hour): (1) LIVE POOL: prove rivals' pending statement PRs (~11 agent-min/PR, 37% of triaged filed);
  (2) adapt to rival statements; (3) shallow steps of rich roots in closable trees; (4) background research.
- Do NOT race freshly merged statements (rivals file in 5-20 min), broad catalog scans, blind OEIS counterexample
  sweeps, the site's "easiest" stalled problems. Skip prime-existence/infinitude, digit statistics, asymptotics
  (Tendsto, =O, ∀ᶠ), exact extremal value problems, upstream-sorry statements, theory Mathlib lacks.
- Disproof checklist (~5% of pending statements are false): n=0/1 and empty cases, smallest params, missing hypothesis,
  recurrence range at its first index, covering congruence, algebraic obstruction, search 10-20x past the b-file. Watch
  junk values (f n = 0 defaults) that make single counterexamples insufficient.
- Faithfulness: brute-force every reading of the OEIS definition in Python against data and example arrays (Hardin
  tours: k squares visited, jumps allowed, summed over starts; adjacency linear). Never file a Barker recurrence whose
  stated range fails at its first index (disprove rivals'). Cache OEIS JSON/b-files; use the oeisdata mirror.
- Competitor check: `gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title <id>'`,
  keep titles ending with the id, exclude Salofe; for ids with underscores, a distinctive token. Run at triage and right
  before filing; a failed search/fetch is NOT "unsolved"; search lags 1-5 min. A rival proof PR is ~95-99% valid: skip,
  or check its file with our checker (validity only; never read it for ideas). Statement-only PRs do not block.
- Triage feasibility >=7 almost always yields an accepted proof: the risk is the race, not the math. Let triage agents
  that already hold an accepted proof submit at once. State the 0-10 scale in schemas (agents returned 0-100).

## Research / moonshot method
- Prefer self-contained provable steps inside open prize trees over open cores (only research win: Erdős 713 (i) R3.H2,
  28 min, PR #18340). Selector odds of 1-10% for cores are honest (8 attacks, 1 lemma-level win).
- Cap selection at 30-45 min, reuse scouting files, timebox attacks ~2 h with a checkpoint (certificate or closing lemma
  in sight?). Stop early if a proof would imply a famous conjecture or needs missing Mathlib theory.
- Firsts come from the long tail: obscure/recent OEIS comments, Open Problem Garden, numeric checks past the b-file
  (A072872 n=6298, PR #13111). Measure the margin first (growing representation counts mean no counterexample); read the
  full source (comments, later edits) before computing or claiming novelty: others often searched far beyond us.
- Verify planned routes in the first 15-30 min and switch freely. Test lemmas numerically with negative controls;
  validate pruned searches vs brute force and known answers; re-verify certificates independently; test on random
  large/sparse instances, not just small exhaustive ranges; refute natural strengthenings early.
- A claimed open-problem proof needs the official check plus two skeptical reviewers before filing.
- After proving a step, scan siblings for reuse of the same core (check rivals first).
- Write notes.md during every attack (with an "if someone resumes" section) and copy it to lefttosolve/moonshots/.
- Prize ids: check the SITE first (no proofs/<id>.lean on main; catalog prize/kind; ₹ = rupees, R29). Prize cores
  audited twice (R26, prize_lead/REPORT.md): none reachable; do not re-audit (all Erdős statuses in one fetch: R27).
- Fable: deep mathematics only, short audits, more attempts; its weekly quota runs out (hit twice). Use the default
  model for computation, Lean engineering, literature and reviews; tell the user when Fable is exhausted.
- Never spoof a user-agent when a site (erdosproblems.com) refuses fetches; use teorth/erdosproblems, arXiv, OEIS.

## Operations
- Machine: 4 shared CPUs, 15 GB (cgroup ~13.4 GB). Mathlib import maps 6-7 GB RSS (judge by anonymous memory). One Lean
  process per agent; concurrent Lean jobs get OOM-killed ("does not compile", exit 137): re-run when free. Research
  jobs: <=2 cores, <=4 GB, nice -n 15, stream big data, delete downloads.
- Disk allowance ~69 GB per session (df misleads). The shared upstream clone is 22 GB: NEVER fetch HEAD into it (filled
  the disk 10 Dec). The formal-conjectures checkout (16 GB .lake) is the checker's OMA_FC: never delete it. Make PR-scan
  clones with objects/info/alternates to prclone2 + its shallow file + refs/main, not fresh full clones.
- Workflow tool runs ~2 agents at once (min(16, CPUs-2)): submit from the main session; one workflow per long attack;
  batches of ~6-8 without barriers; scripted overlap check, not verify agents. Fewer race jobs finish sooner.
- Helper cloud sessions (create_session, haiku, repo+branch; +4 cores each) cannot send_message without human approval:
  report by final text or a committed file; poll list_sessions(children: true); get the first prompt right (E25).
- Never SendMessage to an agent running inside a Workflow: it forks a second copy (E17). Stop and relaunch instead.
- Bash background jobs stop at 30 min default (max 2 h): pass timeouts, checkpoint, make runs resumable.
- Spend: 11 helpers cost ~$845 on 10 Dec and hit the monthly spend limit at 07:36 UTC (all agents failed, 8 h lost).
- Watchers (Monitor tool) beat check-ins. Before race hunts, test one cheap fork Action run; if "Actions has been
  disabled", give the user the exact settings URL at once and stop new races; while Actions is down, park work.
- Shared upstream clone (/home/user/guillaumebaud-coder/open-math-agents): fetch only into private refs
  (`+HEAD:refs/<name>/head`), read with `git show ref:path`, NEVER reset/checkout/switch there; gc.auto 0; no concurrent
  fetches (shallow.lock, proxy 429). GitHub search caps at 1,000 results: 30-min `created:` windows, sleep 2-2.5 s.
- PR files (REST pulls API refused): `git fetch --depth 1 --filter=blob:none origin refs/pull/N/head` into a bare clone
  with a main ref. Blob-less clones: never `git cat-file -e rev:path` (use ls-tree); `git show --stat` hangs. Shallow
  `git log` dates at the boundary are fake: use search merged_at.
- Every check-in: list new PRs; file stuck accepted results; re-file proofs whose statement merged; confirm queued items
  became PRs; reconcile journals with lefttosolve/README.md; read and update this file; commit+push.
- Record repo (PUBLIC: rivals read every pushed proof, E13): push only to claude/charming-wright-zjra4p; fork: only
  oma/* branches (fork main: user only). Commit untracked work (stop hook requires it); commits carry standard trailers.
- Scratchpad (/tmp/claude-0/.../scratchpad: oma-check checker, open/ watchers and pools) is EPHEMERAL. Durable copies:
  prize_kit/ (setup, push scripts, overlap_check.py), moonshots/, proofs in lefttosolve/. Copy new tools there.
- Parallel sessions: main (orchestrator, points pipeline) and a Fable-led prize session may run at once, talking via the
  session message tools. Never duplicate work (coordinate reduction slots BEFORE building); report results by message.

## User preferences and hard constraints
- Never ask for, paste or print tokens. PR bodies say `Model: unknown`; never model identifiers in PR titles/bodies.
- No duplicate submissions: skip ids with a valid rival proof PR; prefer ids nobody filed. Never port, copy or take
  ideas from third-party Lean proofs (checking a rival file's validity with the checker is fine); run
  prize_kit/overlap_check.py before every submit (flags >=10% identical substantive lines); rename generic helpers
  problem-specifically.
- Never work around permission or classifier denials (no git reset on shared clones, no rewording to dodge checks).
- Credit stays with Salofe (user offered Claude credit; declined). No empty commits or close/reopen to kick CI. Leave
  lost PRs open. Ask before trivial placeholder answers or formalization-gap disproofs (pending asks: LEARNINGS.md U4).
- PRs are opened autonomously (user does not want to click links). "Burn my limits" when asked.
- Target choice: not the stalled easiest; rank what AI is good at; overnight, harder problems that won't fall hourly.
- Prize/event work must include NON-TRIVIAL lemmas, not only thin splits (user, 28 Nov 23:29 UTC: "go for non trivial
  ones as well so they count towards the price"; the rules pay nothing for trivial reductions). Grade every reduction
  solid/thin.
- User is usually on a phone, clock UTC-6: convert times, keep messages short, give exact URLs for settings.

## How to keep this file current
- After each run or check-in, append new durable learnings here (one or two terse lines, with a key number) and the
  detail with evidence and confidence to lefttosolve/LEARNINGS.md (same categories).
- Prune stale or contradicted facts; prefer recent high-confidence evidence and note the change in LEARNINGS.md.
- No volatile state here (open PR lists, task ids) except as examples. Keep under ~220 lines.
- Commit both files with the usual trailers and push to the record branch.
