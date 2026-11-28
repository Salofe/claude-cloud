#!/bin/bash
# fire_pair.sh <node> <stagedir>: stagedir holds red.lean (built as <node>.R1) and h1.lean. Picks the smallest free slot R1-R3
# (exact titles, per_page=100), renames the namespace/ids if needed, lints both, pushes oma/<rid> and oma/<rid>.H1, prints BRANCHES <rid>.
set -u
node=$1; st=$2; SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
san(){ echo "$1" | sed 's/[^A-Za-z0-9]/_/g'; }
taken=$(cd /tmp && gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:open in:title $node.R" -f per_page=100 --jq '.items[].title' 2>/dev/null)
k=0; for c in 1 2 3; do grep -qx "$node.R$c" <<<"$taken" || { k=$c; break; }; done
[ $k = 0 ] && { echo "NOSLOT $node"; exit 3; }
rid=$node.R$k; b1=$node.R1
sed -e "s/$(echo $b1 | sed 's/\./\\./g')/$rid/g" -e "s/R_$(san $b1)/R_$(san $rid)/g" $st/red.lean > $SP/oma-check/reductions/$rid.lean
sed -e "s/$(echo $b1 | sed 's/\./\\./g')/$rid/g" -e "s/R_$(san $b1)/R_$(san $rid)/g" $st/h1.lean > $SP/oma-check/proofs/$rid.H1.lean
cd $SP/oma-check
for f in reductions/$rid.lean proofs/$rid.H1.lean; do python3 -I tools/lint.py $f data/catalog.json | grep -q '"ok": true' || { echo "LINTFAIL $f"; exit 4; }; done
$SP/push_file.sh reductions $rid >/dev/null & $SP/push_file.sh proofs $rid.H1 >/dev/null; wait
echo "BRANCHES $rid oma/$rid oma/$rid.H1"
