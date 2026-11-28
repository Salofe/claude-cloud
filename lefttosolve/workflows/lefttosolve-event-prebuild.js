export const meta = {
  name: 'lefttosolve-event-prebuild',
  description: 'Erdős event: prebuild checked sub-reduction + H1 pairs for the H-nodes of pending rival reductions, staged to fire within a minute of the parent merge',
  phases: [
    { title: 'Prebuild', detail: 'per pending parent reduction: pick its best open core node, design a real-lemma split, prove H1, official checks, stage' },
  ],
}
const SP = '/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad'
const UP = '/home/user/guillaumebaud-coder/open-math-agents'
const PRR = SP + '/open/prrepo'
const FC = '/home/user/google-deepmind/formal-conjectures'
const EV = '/home/user/claude-cloud/lefttosolve/event142'
const ITEMS = (args && args.items) || []
const SCH = { type: 'object', properties: {
  parent_rid: { type: 'string' }, parent_pr: { type: 'integer' }, parent_blob: { type: 'string' },
  node: { type: 'string', description: 'the H-node of the parent reduction we split, e.g. <parent_rid>.H2' },
  node_points: { type: 'integer' }, stage_dir: { type: 'string' },
  status: { type: 'string', enum: ['staged', 'failed', 'skipped'] }, notes: { type: 'string' } },
  required: ['parent_rid', 'parent_pr', 'parent_blob', 'node', 'node_points', 'stage_dir', 'status', 'notes'] }
log(`${ITEMS.length} pending parents`)
const out = await pipeline(ITEMS, it => agent(`CONTEXT. lefttosolve.com Erdős event (ends 17:00 UTC 29 Nov): a $10,000 pot is split by points of ACCEPTED steps/reductions on Erdős #142, #1052, #396, #101 from PRs opened during the event. A reduction reductions/<rid>.lean (rid = <node>.R<k>, at most 3 per node) declares namespace OMA.R_<rid with every non-alphanumeric char replaced by _>, defs H1, H2 (Props; they may not mention the target, main or each other; no other defs) and theorem main : H1 → H2 → <node statement>. Its steps <rid>.H<i> are worth floor(node points / number of H's). Trivial splits are refused: H1 must be a genuine lemma (a criterion, a classical theorem specialised, a finite range checked by computation, a structural lemma), H2 the remaining core, and H2 must not be stronger than the node.
WHY NOW. Account DPS0340 claims all three reduction slots of every node within 2-6 minutes of its parent reduction merging. We win slots by having a checked pair ready BEFORE the parent merges and firing it within a minute of the merge. Your job: PREBUILD and STAGE one such pair; do NOT push or file anything.

ITEM: pending parent reduction ${it.rid} (open PR #${it.pr} by ${it.user}; the parent node is worth ${it.pp} points).
1. Fetch the parent file: git -C ${PRR} fetch -q --filter=blob:none --depth 1 origin +pull/${it.pr}/head:refs/pre/${it.pr} && git -C ${PRR} show refs/pre/${it.pr}:reductions/${it.rid}.lean (retry on lock errors). If another open PR has the same title and is OLDER, use the oldest one that is not rejected (site API https://lefttosolve.com/api/pending?handle=<user> shows state) and say so. Record parent_blob = git hash-object of that exact file. If reductions/${it.rid}.lean is ALREADY on upstream main (git -C ${UP} fetch -q --depth 1 origin +HEAD:refs/pre/head ; git -C ${UP} ls-tree --name-only refs/pre/head reductions/), return skipped (the race is already over).
2. Put the parent file and all its ancestor reduction files from main into ${SP}/oma-check/reductions/ so the local checker resolves its module.
3. Read its H's. For each H<i>: exact-title search for open proof PRs titled ${it.rid}.H<i> (gh api -X GET search/issues -f q='repo:lefttosolve2/open-math-agents is:pr is:open in:title ${it.rid}.H<i>' -f per_page=100; 2.2 s between searches). Choose the most valuable H<i> that is a genuine open core (no rival proof PR, not provable outright in an hour). If none, return skipped.
4. Design <node>.R1 (node = ${it.rid}.H<i>): import OMAReductions.R_<sanitized parent rid> then import Mathlib; namespace OMA.R_<sanitized node>_R1; H1 a genuine lemma you can prove within ~60 minutes, H2 the remaining core (not stronger than the node). REUSE OUR OWN accepted files where the mathematics matches (they are ours; reuse freely): Kummer carry criterion ${EV}/Erdos396.erdos_396.R1.H2.R3.lean + .H1.lean, digit-shift lemma ${EV}/Erdos396.erdos_396.R1.H2.R2.H2.R1.lean + .H1.lean and ${EV}/Erdos396.erdos_396.R1.H2.R3.H2.R2.lean + .H1.lean, carry certificate ${EV}/Erdos396.erdos_396.R1.H2.R3.H2.R1.lean + .H1.lean, Erdős 1052 unitary-perfect lemmas ${EV}/Erdos1052.erdos_1052.R3*.lean. NEVER open other accounts' proofs/ files; never copy third-party Lean proofs (reading their reduction statements is fine).
5. Write ${SP}/oma-check/reductions/<node>.R1.lean and ${SP}/oma-check/proofs/<node>.R1.H1.lean (first line import OMAReductions.R_<sanitized node>_R1, then Mathlib only, exactly one theorem OMA.solution : OMA.R_<sanitized node>_R1.H1 := ..., helpers in namespace OMA.Helpers with node-specific names). Official check, reduction first: cd ${SP}/oma-check && export PATH="$HOME/.elan/bin:$PATH" OMA_FC=${FC} && python3 -I tools/lint.py <file> data/catalog.json && bash tools/check.sh <file> <your dir>/verdict.json ; both must be accepted. Lint: no double quotes; no sorry/admit/axiom/native_decide/unsafe/partial/opaque/macro/syntax/elab/notation/infix/attribute/meta/IO/#commands; only @[simp]/@[local simp]; set_option only maxHeartbeats/maxRecDepth/synthInstance.* <n> in. Iterate with cd ${FC} && lake env lean <scratch> (one Lean process at a time; another agent also runs Lean). Overlap: python3 -I ${SP}/overlap_check.py <proof> must not be SUSPICIOUS.
6. STAGE: mkdir -p ${SP}/prebuilt/<node> ; copy the reduction to ${SP}/prebuilt/<node>/red.lean and the proof to ${SP}/prebuilt/<node>/h1.lean (keep the R1 names; the firing script renames to R2/R3 if needed). Append ONE line to ${SP}/open/mon/pairs_at_merge.txt: '${it.rid} <parent_blob> <node> ${SP}/prebuilt/<node>'. Copy both files also to ${EV}/prebuilt/ (mkdir -p). Return staged.
Work fast: the parent may merge within 1-2 hours. Give up after about 75 minutes (return failed with notes).`, { label: `prebuild:${it.rid.replace(/^Erdos(\d+)\.erdos_\d+\./, 'E$1.')}`, phase: 'Prebuild', schema: SCH }))
return { results: out }
