#!/bin/bash
# fire_pair.sh <node> <stagedir>: stagedir holds red.lean (built as <node>.R<j>, j read from its namespace) and h1.lean.
# Picks the smallest free slot R1-R3 (open PR titles, exact, plus slots this session already pushed: claimed_slots.txt),
# renames the namespace/ids if needed, lints both, pushes oma/<rid> and oma/<rid>.H1, prints BRANCHES <rid>.
set -u
node=$1; st=$2; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
CL=$SP/open/mon/claimed_slots.txt; touch $CL
san(){ echo "$1" | sed 's/[^A-Za-z0-9]/_/g'; }
j=$(grep -o "^namespace OMA.R_$(san $node)_R[0-9]" $st/red.lean | head -1 | sed 's/.*_R//'); [ -z "$j" ] && { echo "NOBUILTSLOT $st"; exit 5; }
# one quoted phrase search per slot (a broad in:title search caps at 100 hits and missed weed1231's #47268, 28 Nov 23:53);
# counts open PRs that are not rejected-and-stale too: any open PR with the exact title holds or contests the slot
taken=$(cat $CL; for c in 1 2 3; do (cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title \"$node.R$c\"" -f sort=created -f order=desc -f per_page=100 --jq '.items[].title' 2>/dev/null); sleep 1; done)
k=0; for c in 1 2 3; do grep -qx "$node.R$c" <<<"$taken" || { k=$c; break; }; done
[ $k = 0 ] && { echo "NOSLOT $node"; exit 3; }
rid=$node.R$k; b1=$node.R$j
sed -e "s/$(echo $b1 | sed 's/\./\\./g')/$rid/g" -e "s/R_$(san $b1)/R_$(san $rid)/g" $st/red.lean > $SP/oma-check/reductions/$rid.lean
sed -e "s/$(echo $b1 | sed 's/\./\\./g')/$rid/g" -e "s/R_$(san $b1)/R_$(san $rid)/g" $st/h1.lean > $SP/oma-check/proofs/$rid.H1.lean
cd $SP/oma-check
for f in reductions/$rid.lean proofs/$rid.H1.lean; do python3 -I tools/lint.py $f data/catalog.json | grep -q '"ok": true' || { echo "LINTFAIL $f"; exit 4; }; done
echo "$rid" >> $CL
$SP/push_file.sh reductions $rid >/dev/null & $SP/push_file.sh proofs $rid.H1 >/dev/null; wait
echo "BRANCHES $rid oma/$rid oma/$rid.H1"
