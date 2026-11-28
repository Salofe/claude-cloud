export const meta = {
  name: 'lefttosolve-e142-steps',
  description: 'Erdős 142 campaign: find provable reduction steps (merged or pending reductions), prove them, check, file first; loop over new reductions',
  phases: [
    { title: 'Scout', detail: 'list every Erdos142 reduction step (on main or in a pending reduction PR), its status and rivals' },
    { title: 'Prove', detail: 'full Lean proof of each promising step, official lint + check.sh' },
    { title: 'Submit', detail: 'competitor check, provenance, fork Action PR (or queue), watcher list for pending reductions' },
  ],
}
const SP = '/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad'
const UP = '/home/user/guillaumebaud-coder/open-math-agents'
const PRR = SP + '/open/prrepo'
const FC = '/home/user/google-deepmind/formal-conjectures'
const ROUNDS = (args && args.rounds) || 4
const CTX = `
CONTEXT (shared). The site lefttosolve.com runs a 24-hour campaign on Erdős 142 ($10,000 prize, shared among contributors by their merged pull requests). Targets: Erdos142.erdos_142.variants.lower (r_k(N) = o(N / log N)), .isTheta and .three. Other teams split them into reductions: a reduction file reductions/<rid>.lean declares hypotheses H1, H2, ... (each a Prop) and proves the parent from them. A STEP is <rid>.H<k>; proving it means a file proofs/<rid>.H<k>.lean whose first line is import OMAReductions.R_<rid with every non-alphanumeric character replaced by _>, then Mathlib imports only, and exactly one theorem OMA.solution : OMA.R_<sanitized rid>.H<k> := ... (helpers in namespace OMA.Helpers). Example of an accepted step file of ours: /home/user/claude-cloud/lefttosolve/Erdos142.erdos_142.variants.lower.R2.H2.lean . Only the FIRST merged proof of a step scores; a valid proof of any ancestor makes descendants worthless; there is NO disproof form for steps (a false step cannot score: skip it). Steps of a 4th or later reduction of a node (any .R4., .R5., ... in the path) score 0 under the ledger rule too_many_reductions: skip them. Since 18:45 UTC the desk hands out only steps proved nowhere, and many easy steps follow from openai/math's library, so expect 3-10 rival PRs within seconds of a reduction merge.
- Upstream main: git -C ${UP} fetch -q --depth 1 origin +HEAD:refs/e142w/head ; list with git -C ${UP} ls-tree --name-only refs/e142w/head reductions/ proofs/ | grep Erdos142 ; read with git -C ${UP} show refs/e142w/head:<path>. NEVER reset/checkout in that clone.
- Pending (unmerged) reductions are open PRs titled <rid> (ending in .R<n>): gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open Erdos142' -f per_page=100 --paginate --jq '.items[] | [.number,.user.login,.title,.created_at] | @tsv' (gh only for this search; on rate limit wait 60 s). Fetch a PR file: git -C ${PRR} fetch -q --filter=blob:none --depth 1 origin pull/<n>/head && git -C ${PRR} show FETCH_HEAD:reductions/<rid>.lean (run the show in the same command; FETCH_HEAD is shared).
- You may read reduction files (their statements and glue lemmas define what must be proved). NEVER open other teams' proofs/ files for ideas and never copy third-party Lean proofs (you may only run a rival proof file through the checker to judge validity).
- Local check: copy the reduction file to ${SP}/oma-check/reductions/<rid>.lean (also for pending reductions), put the proof at ${SP}/oma-check/proofs/<step>.lean, then: cd ${SP}/oma-check && export PATH="$HOME/.elan/bin:$PATH" OMA_FC=${FC} && python3 -I tools/lint.py proofs/<step>.lean data/catalog.json && bash tools/check.sh proofs/<step>.lean <your dir>/verdict.json ; the verdict must be accepted. Iterate with scratch files: cd ${FC} && lake env lean <file> (one Lean process at a time per agent). 4 CPUs / 15 GB shared: keep kernel computations modest.
- Lint: no double-quote characters; no sorry/admit/axiom/native_decide/unsafe/partial/opaque/macro/syntax/elab/notation/infix/prefix/postfix/initialize/attribute/meta/IO, no #commands, no 'decide := true'; only @[simp]/@[local simp]; set_option only maxHeartbeats/maxRecDepth/synthInstance.* with a number and 'in'. Axioms within propext, Classical.choice, Quot.sound. Grep Mathlib (${FC}/.lake/packages/mathlib/Mathlib) for every lemma name; never guess.
- Competitor check for a step: gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title <step>' --jq '.items[] | select(.title == \"<step>\") | \"\\(.number) \\(.user.login) \\(.created_at)\"' ; ignore Salofe. If the reduction is merged and another account opened a proof PR for the step AFTER the reduction merged, assume it is valid and skip (unless the official checker rejects that file). If the reduction is still pending, every early proof PR fails CI until the merge; we file early anyway and the main session's watcher re-files at merge.
`
const SCOUT = { type: 'object', properties: { candidates: { type: 'array', items: { type: 'object', properties: {
  step: { type: 'string' }, rid: { type: 'string' }, reduction_merged: { type: 'boolean' }, reduction_pr: { type: 'integer', description: '0 if merged' },
  statement: { type: 'string', description: 'the Lean statement of H_k, verbatim' }, rivals: { type: 'string' },
  feasibility: { type: 'integer', description: '0-10 scale: 10 = routine Lean today, 6 = a few hours, 3 or less = research or needs theory Mathlib lacks' },
  reason: { type: 'string' } }, required: ['step', 'rid', 'reduction_merged', 'reduction_pr', 'statement', 'rivals', 'feasibility', 'reason'] } } }, required: ['candidates'] }
const ATT = { type: 'object', properties: { step: { type: 'string' }, status: { type: 'string', enum: ['accepted', 'partial', 'failed', 'skipped'] }, file: { type: 'string' }, notes: { type: 'string' } }, required: ['step', 'status', 'file', 'notes'] }
const SUB = { type: 'object', properties: { step: { type: 'string' }, submitted: { type: 'boolean' }, pr_url: { type: 'string' }, queued: { type: 'boolean' }, reason: { type: 'string' } }, required: ['step', 'submitted', 'pr_url', 'queued', 'reason'] }
const tried = new Set(args && args.skip ? args.skip : [])
const all = []
for (let round = 1; round <= ROUNDS; round++) {
  phase('Scout')
  const sc = await agent(`${CTX}
SCOUT round ${round}. List EVERY step of every Erdos142 reduction, both on main and in pending reduction PRs (open PRs whose title is an Erdos142 rid ending in .R<n>, by any account). For each step: is it proved on main (proofs/<step>.lean)? Is any ancestor proved (then skip)? Is it itself reduced further (reductions/<step>.R<n>.lean on main: then list the sub-steps instead)? Open rival proof PRs (titles equal to the step id, other accounts, with created_at)? Read the exact Lean statement of H_k and judge feasibility on the 0-10 scale: elementary real analysis, summability, monotonicity, counting, covering lemmas, glue between stated bounds are feasible; statements equivalent to Szemeredi-type quantitative bounds, Kelley-Meka, van der Waerden bounds or the open problem itself are 0-2. Exclude these already handled ids: ${[...tried].join(', ') || 'none'}. Return only steps that are not proved on main and have no proved ancestor, sorted by feasibility (highest first), at most 12.`, { label: `scout:r${round}`, phase: 'Scout', schema: SCOUT })
  const cands = (sc && sc.candidates ? sc.candidates : []).filter(c => c.feasibility >= 6 && !tried.has(c.step)).slice(0, 6)
  log(`round ${round}: ${cands.length} feasible steps (${cands.map(c => c.step.replace('Erdos142.erdos_142.variants.', '')).join(', ')})`)
  if (!cands.length) break
  cands.forEach(c => tried.add(c.step))
  const out = await pipeline(cands,
    c => agent(`${CTX}
PROVE step ${c.step} (reduction ${c.rid}, ${c.reduction_merged ? 'merged on main' : 'PENDING in PR #' + c.reduction_pr}). Statement of H: ${c.statement}
Scout notes: ${c.reason}. Rivals seen: ${c.rivals}.
First re-run the competitor check; if a valid rival exists per the rule above, return status skipped. Then write the proof at ${SP}/oma-check/proofs/${c.step}.lean (reduction file placed in ${SP}/oma-check/reductions/), get the official lint + check.sh ACCEPTED, and run python3 -I ${SP}/overlap_check.py ${SP}/oma-check/proofs/${c.step}.lean (must not be SUSPICIOUS). Work fast: other agents race for the same steps. Return status accepted with the file path, or partial/failed with notes.`, { label: `prove:${c.step.replace('Erdos142.erdos_142.variants.', '')}`, phase: 'Prove', schema: ATT }),
    (att, c) => (att && att.status === 'accepted') ? agent(`${CTX}
SUBMIT the accepted proof of step ${c.step} now. 1. Re-run lint + check.sh on ${att.file}; do not submit unless accepted. 2. Competitor check again. 3. Follow ${SP}/SUBMIT_PROCEDURE.md exactly (read it first, including step 0 NO DUPLICATES): private worktree from origin/oma-base, branch oma/${c.step}, add exactly proofs/${c.step}.lean, push, open the PR with the fork Action (if the classifier denies you, queue the line in ${SP}/open/pr_queue.jsonl and report queued). PR body: Lease: none (Erdős 142 campaign step) / Agent: claude-code / Model: unknown / blank line / Problem: https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower / ${c.reduction_merged ? '' : 'Proves step ' + c.step + ' of the reduction in #' + c.reduction_pr + ', which must be merged first. / '}Checked locally with tools/check.sh: ACCEPTED (axioms within propext, Classical.choice, Quot.sound). / then the footer from SUBMIT_PROCEDURE.md. 4. ${c.reduction_merged ? 'Nothing else.' : 'Append the line: ' + c.step + ' <your PR number> to ' + SP + '/open/mon/step_waits.txt (the watcher re-files when the reduction merges).'} 5. Copy the proof to /home/user/claude-cloud/lefttosolve/${c.step}.lean.`, { label: `submit:${c.step.replace('Erdos142.erdos_142.variants.', '')}`, phase: 'Submit', schema: SUB }) : null)
  all.push(...out.filter(Boolean))
}
return { results: all, tried: [...tried] }
