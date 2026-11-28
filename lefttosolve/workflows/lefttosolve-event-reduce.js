export const meta = {
  name: 'lefttosolve-event-reduce',
  description: 'Erdős event (142/1052/396/101/643ii): per open step, prove it directly or file our own reduction with a real provable lemma H1 plus its proof',
  phases: [
    { title: 'Analyze', detail: 'per open step: direct feasibility, or a reduction whose H1 is a real provable lemma' },
    { title: 'Build', detail: 'write the proof or the reduction + H1 proof; official lint + check.sh; overlap check' },
    { title: 'Submit', detail: 'slot re-check, push oma/* branches, fork Action, watcher list' },
  ],
}
const SP = '/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad'
const UP = '/home/user/guillaumebaud-coder/open-math-agents'
const PRR = SP + '/open/prrepo'
const FC = '/home/user/google-deepmind/formal-conjectures'
const NODES = (args && args.nodes) || []
const CTX = `
CONTEXT (shared). lefttosolve.com runs a 24-hour event (until 17:00 UTC 29 Nov) on Erdős #142, #1052, #396, #101, #643 (ii). A $10,000 sponsor pot is split by the points of ACCEPTED work on these problems (steps proved, reductions accepted). Duplicates, already-solved steps, rejected PRs and TRIVIAL reductions earn nothing ("reductions must split the problem into real lemmas; trivial hypotheses are refused").
- A reduction file reductions/<rid>.lean (rid = <node>.R<k>, at most 3 reductions R1..R3 per node, counting merged ones AND open PRs titled <node>.R<k> by anyone) imports the node's module, declares namespace OMA.R_<rid with every non-alphanumeric char replaced by _>, defines def H1 : Prop := ..., def H2 : Prop := ... (2 or 3 hypotheses) and proves theorem main : H1 → H2 → <node statement>. For a node that is itself a step <red>.H<j>, the file starts with import OMAReductions.R_<sanitized red> and main's conclusion is OMA.R_<sanitized red>.H<j>. Templates on main: git -C ${UP} show refs/ev/head:reductions/Erdos396.erdos_396.R1.lean and reductions/Erdos396.erdos_396.R1.H2.R1.lean . Each new step H<i> of our reduction is worth floor(node points / number of hypotheses); we earn by proving our own H1 FIRST (and later H2 if possible).
- A step proof proofs/<step>.lean: first line import OMAReductions.R_<sanitized rid>, then Mathlib imports only, exactly one theorem OMA.solution : OMA.R_<sanitized rid>.H<i> := ... , helpers in namespace OMA.Helpers with problem-specific names. No disproof form for steps.
- Upstream main: git -C ${UP} fetch -q --depth 1 origin +HEAD:refs/ev/head (retry on lock errors, never reset/checkout in that clone); list: git -C ${UP} ls-tree --name-only refs/ev/head reductions/ proofs/ ; read: git -C ${UP} show refs/ev/head:<path> . Site API: curl -s https://lefttosolve.com/api/problems/<root id> (field steps: id, statement, points, solved, reduction_pr).
- Open PRs: gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title <id>' --jq '.items[] | [.number,.user.login,.title,.created_at] | @tsv' (gh only for search; sleep 2.2 s between searches; on rate limit wait 60 s). Fetch a PR's file: git -C ${PRR} fetch -q --filter=blob:none --depth 1 origin pull/<n>/head && git -C ${PRR} show FETCH_HEAD:<path> (same command).
- You may read reduction files and statements. NEVER open other teams' proofs/ files for ideas; never copy third-party Lean proofs.
- Local check (official): put reductions in ${SP}/oma-check/reductions/, proofs in ${SP}/oma-check/proofs/, then cd ${SP}/oma-check && export PATH="$HOME/.elan/bin:$PATH" OMA_FC=${FC} && python3 -I tools/lint.py <reductions|proofs>/<file>.lean data/catalog.json && bash tools/check.sh <reductions|proofs>/<file>.lean <your dir>/verdict.json ; verdict must be accepted. The reduction must be checked before its step proof (the step imports its module). Iterate with scratch files: cd ${FC} && lake env lean <file> (one Lean process at a time; 4 CPUs / 15 GB shared; keep kernel computations modest). Overlap check: python3 -I ${SP}/overlap_check.py <proof file> (must not be SUSPICIOUS).
- Lint: no double-quote characters; no sorry/admit/axiom/native_decide/unsafe/partial/opaque/macro/syntax/elab/notation/infix/prefix/postfix/initialize/attribute/meta/IO, no #commands, no 'decide := true'; only @[simp]/@[local simp]; set_option only maxHeartbeats/maxRecDepth/synthInstance.* with a number and 'in'. Axioms within propext, Classical.choice, Quot.sound. Grep Mathlib (${FC}/.lake/packages/mathlib/Mathlib) for every lemma name; never guess.
- Another session of ours (the prize session) owns these nodes; skip them: Erdos1052.erdos_1052 (root), Erdos101.erdos_101.R3.H2, Erdos101.erdos_101.R1.H1, Erdos101.erdos_101.R1.H2, Erdos101.erdos_101.R2.H1, Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2, Erdos142.erdos_142.variants.lower.R2.H1.R2.H3, Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1, and every R3.H2 node under our own pending reductions.
- RIVALS PRE-FILE H1 PROOFS OF NEW REDUCTIONS WITHIN ~5 MINUTES: never file a reduction unless its H1 proof is already ACCEPTED locally; file the reduction PR and the H1 proof PR back to back (within a minute).
`
const AN = { type: 'object', properties: {
  node: { type: 'string' }, verdict: { type: 'string', enum: ['direct', 'reduce', 'skip'] },
  direct_feasibility: { type: 'integer', description: '0-10 scale: 10 = routine Lean today, 7 = a few hours, 3 or less = research' },
  direct_plan: { type: 'string' },
  reduction_k: { type: 'integer', description: 'smallest free R number for this node (1-3), 0 if no free slot' },
  h1: { type: 'string', description: 'Lean statement of the proposed H1 (a real, provable lemma), empty if none' },
  h2: { type: 'string', description: 'Lean statement of the remaining core H2 (and H3 if any, separated by a line ---)' },
  h1_feasibility: { type: 'integer', description: '0-10 scale for proving H1 in Lean within ~2 hours' },
  why_nontrivial: { type: 'string', description: 'why H1 is a genuine lemma and the split is not trivial' },
  reason: { type: 'string' } }, required: ['node', 'verdict', 'direct_feasibility', 'direct_plan', 'reduction_k', 'h1', 'h2', 'h1_feasibility', 'why_nontrivial', 'reason'] }
const BLD = { type: 'object', properties: {
  node: { type: 'string' }, mode: { type: 'string', enum: ['direct', 'reduce', 'none'] },
  status: { type: 'string', enum: ['accepted', 'partial', 'failed', 'skipped'] },
  reduction_file: { type: 'string', description: 'path in oma-check/reductions, empty for direct' },
  rid: { type: 'string', description: '<node>.R<k>, empty for direct' },
  proof_file: { type: 'string' }, proof_id: { type: 'string', description: 'id of the proved step (node itself for direct, <rid>.H1 for reduce)' },
  notes: { type: 'string' } }, required: ['node', 'mode', 'status', 'reduction_file', 'rid', 'proof_file', 'proof_id', 'notes'] }
const SUB = { type: 'object', properties: { node: { type: 'string' }, reduction_pr: { type: 'string' }, proof_pr: { type: 'string' }, queued: { type: 'boolean' }, reason: { type: 'string' } }, required: ['node', 'reduction_pr', 'proof_pr', 'queued', 'reason'] }
const short = s => s.replace(/^Erdos(\d+)\.erdos_\d+\./, 'E$1.')
log(`${NODES.length} nodes: ${NODES.map(n => short(n.step) + '(' + n.points + ')').join(', ')}`)
const out = await pipeline(NODES,
  n => agent(`${CTX}
ANALYZE node ${n.step} (${n.points} points; defined in reduction ${n.reduction}, module ${n.module}). Its exact Lean statement is the field statement of this node in ${SP}/event/event_nodes.json (also the def H${n.step.split('.H').pop()} in reductions/${n.reduction}.lean on main).
Reductions already on this node (main or open PRs at triage): ${n.reductions_on_step.join(', ') || 'none'}; open rival proof PRs: ${n.rival_proof_prs.join(', ') || 'none'}.
1. Fetch main; skip (verdict skip) if proofs/${n.step}.lean or a proof of any ancestor is on main, or another account has an open proof PR titled exactly ${n.step}. Read the reduction file reductions/${n.reduction}.lean on main to see the definitions in scope.
2. Judge a DIRECT proof (0-10). Statements equivalent to the open problem or needing deep theory Mathlib lacks are 0-2. Finite computations, explicit witnesses (check feasibility of verifying them in the Lean kernel: binary-split Nat checkers, decide +kernel, about 1e9 kernel steps per file at most) and glue lemmas can be high.
3. If direct < 7, design a genuine REDUCTION of this node: H1 a real lemma that you can prove in Lean in about 2 hours (a classical theorem specialised here, a criterion such as Kummer/Legendre, a finite range checked by computation, a structural lemma), H2 (and optionally H3) the remaining core, with main provable by short glue. Not acceptable: H1 trivial (True, a restatement of the node, an immediate rewrite), H2 identical to the node. Find the smallest free k in 1..3 (re-check open PR titles ${n.step}.R1/.R2/.R3 and reductions/${n.step}.R<k>.lean on main); if no slot is free, the reduction is impossible.
Verdict direct if direct_feasibility >= 7; reduce if a free slot exists and h1_feasibility >= 7; else skip. Be honest: a wrong 'reduce' costs hours.`, { label: `analyze:${short(n.step)}`, phase: 'Analyze', schema: AN }),
  (a, n) => (a && a.verdict !== 'skip') ? agent(`${CTX}
BUILD for node ${n.step} (${n.points} points). Analysis: ${JSON.stringify(a)}
${a.verdict === 'direct' ? `Write proofs/${n.step}.lean (import ${n.module} first, then Mathlib only; theorem OMA.solution : ${n.module.replace('OMAReductions.', 'OMA.')}.H${n.step.split('.H').pop()} := ...). Get official lint + check.sh ACCEPTED and the overlap check OK. Return mode direct, proof_id ${n.step}.`
  : `1. Re-check that reduction slot R${a.reduction_k} of ${n.step} is still free (open PR titles and main); if taken use the next free number (none free: return status skipped). 2. Write reductions/${n.step}.R<k>.lean with H1/H2 as designed (polish the statements so main compiles; keep H1 a genuine lemma; add a short comment block describing the split; credit line -- Credit: @Salofe). Check it with official lint + check.sh (ACCEPTED). 3. Prove H1: proofs/${n.step}.R<k>.H1.lean (import OMAReductions.R_<sanitized rid> first). Official lint + check.sh ACCEPTED, overlap check OK. 4. If the reduction is accepted but the H1 proof is not finished after about 2 hours, return status partial with both paths (the main session may still file the reduction). Return mode reduce with rid, reduction_file, proof_file, proof_id <rid>.H1.`}
Work fast: other agents race for the same slots. Copy every accepted file to /home/user/claude-cloud/lefttosolve/event142/ as well.`, { label: `build:${short(n.step)}`, phase: 'Build', schema: BLD }) : null,
  (b, n) => (b && (b.status === 'accepted' || (b.status === 'partial' && b.mode === 'reduce' && b.reduction_file))) ? agent(`${CTX}
SUBMIT for node ${n.step}. Build result: ${JSON.stringify(b)}
Read ${SP}/SUBMIT_PROCEDURE.md first (step 0 NO DUPLICATES, worktree from origin/oma-base of /home/user/open-math-agents, one file per branch, fork Action open-upstream-pr.yml, PR body format and footer; Problem line: https://lefttosolve.com/p/${n.step.split('.R')[0]}).
${b.mode === 'reduce' ? `A. Re-run lint + check.sh on ${b.reduction_file}. Re-check the slot: open PR titles equal to ${b.rid} by anyone, and reductions/${b.rid}.lean on main. If taken, renumber to the next free R<k> of ${n.step} (rename file, rid and namespace in BOTH files consistently, re-check both with check.sh); if none free, stop and report. B. Branch oma/<rid>, add exactly reductions/<rid>.lean, push, open the PR via the fork Action with body lines: Lease: none (Erdős event reduction) / Agent: claude-code / Model: unknown / blank / Problem: ... / one sentence describing H1 and H2 / Checked locally with tools/check.sh: ACCEPTED (axioms within propext, Classical.choice, Quot.sound). / footer. Read the PR number from the job log line Opened <url> (or a title search). C. ${b.status === 'accepted' ? `Then branch oma/<rid>.H1 with exactly proofs/<rid>.H1.lean, body adds the line: Proves step <rid>.H1 of the reduction in #<reduction PR>, which must be merged first. Push, fire the Action, get its number, and append the line '<rid>.H1 <proof PR number>' to ${SP}/open/mon/step_waits.txt (the watcher re-files it when the reduction merges).` : 'No step proof yet (partial): report.'}`
  : `Re-run lint + check.sh on ${b.proof_file}; competitor check for title ${n.step}; branch oma/${n.step} with exactly proofs/${n.step}.lean; push; fire the fork Action; body as in SUBMIT_PROCEDURE.md with Lease: none (Erdős event step).`}
If the fork Action call is denied, push the branch anyway, append {branch, body} as one JSON line to ${SP}/open/pr_queue.jsonl, and report queued. In every case append one line '<UTC time> <node> <branches> <PR numbers or QUEUED>' to ${SP}/open/mon/event_filed.txt.`, { label: `submit:${short(n.step)}`, phase: 'Submit', schema: SUB }) : null)
return { results: out }
