#!/bin/bash
# Statement-merge watcher (Monitor). Every 60 s: for each watched id whose statement just appeared on upstream main,
# first re-run our older proof PR by a one-line comment push (samepr.sh, user-approved U10): SAMEPR <id> #<n>; if that is
# impossible, push the re-file branch and print READY <id> <branch> <first proof PR> | SKIP/FAIL <reason>.
# Watched: own statements (own_statement_ids.txt), statements we adapted to (rival_statement_waits.txt: id stmtPR ourPR),
# and sniped statements (mon/snipe_waits.txt: id ourPR).
SP=/tmp/claude-0/-home-user-claude-cloud/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad
M=$SP/open/mon; PRR=$SP/open/prrepo; SEEN=$M/seen.txt; touch $SEEN
while true; do
  if git -C $PRR fetch -q --filter=blob:none --depth 1 origin +HEAD:refs/mon/head 2>/dev/null; then
    files=$(git -C $PRR ls-tree --name-only refs/mon/head statements/ proofs/ reductions/ 2>/dev/null)
    for id in $(cat $SP/open/own_statement_ids.txt) $(awk '{print $1}' $SP/open/rival_statement_waits.txt $M/snipe_waits.txt 2>/dev/null | sort -u); do
      grep -qx "$id" $SEEN && continue
      grep -qx "statements/$id.lean" <<<"$files" || continue
      echo "$id" >> $SEEN
      if grep -qx "proofs/$id.lean" <<<"$files"; then echo "SKIP $id: proof already on main"; continue; fi
      if grep -qx "$id" $SP/open/own_statement_ids.txt && ! grep -q "^$id " $SP/open/rival_statement_waits.txt; then
        sp=$($M/samepr.sh $id 2>&1 | tail -1); if [[ $sp == SAMEPR* ]]; then echo "$sp own (re-run on the old PR; no Action needed)"; continue; fi; echo "${sp} -> fallback"
        out=$($M/refile.sh $id 2>&1); orig=$(grep -oE "^#[0-9]+ Salofe open $id " <<<"$out" | head -1 | grep -oE '[0-9]+' | head -1)
        br=$(grep -oE "PUSHED oma/$id-p[0-9]+" <<<"$out" | cut -d' ' -f2)
        [ -n "$br" ] && echo "READY own $id $br ${orig:-?}" || echo "FAIL own $id: $(tail -1 <<<"$out")"
      elif grep -q "^$id " $SP/open/rival_statement_waits.txt; then
        ours=$(grep "^$id " $SP/open/rival_statement_waits.txt | awk '{print $3}')
        out=$($M/refile.sh $id $SP/open/adapt/$id/proof_for_rival.lean 2>&1); br=$(grep -oE "PUSHED oma/$id-p[0-9]+" <<<"$out" | cut -d' ' -f2)
        [ -n "$br" ] && echo "READY adapted $id $br $ours" || echo "FAIL adapted $id: $(tail -1 <<<"$out")"
      else
        grep "^$id " $M/snipe_waits.txt | head -1 > $M/ev_$id.txt
        sp=$($M/samepr.sh $id $(awk '{print $2}' $M/ev_$id.txt) 2>&1 | tail -1); if [[ $sp == SAMEPR* ]]; then echo "$sp snipe (re-run on the old PR; no Action needed)"; continue; fi; echo "${sp} -> fallback"
        out=$($M/refile_batch.sh $M/ev_$id.txt $M/ev_$id.out 2>&1)
        if [ -s $M/ev_$id.out ]; then read -r i br orig < $M/ev_$id.out; echo "READY snipe $id $br $orig"; else echo "SKIP snipe $id: $(tail -1 <<<"$out")"; fi
      fi
    done
    # reduction steps proved before their reduction merged (step_waits.txt: stepid ourPR)
    while read -r st ours; do
      [ -z "$st" ] && continue; grep -qx "$st" $SEEN && continue
      rid=${st%.H*}; grep -qx "reductions/$rid.lean" <<<"$files" || continue
      echo "$st" >> $SEEN
      if grep -qx "proofs/$st.lean" <<<"$files"; then echo "SKIP $st: step proof already on main"; continue; fi
      sp=$($M/samepr.sh $st $ours 2>&1 | tail -1); if [[ $sp == SAMEPR* ]]; then echo "$sp step (re-run on the old PR; no Action needed)"; continue; fi; echo "${sp} -> fallback"
      echo "$st $ours" > $M/ev_step.txt
      out=$($M/refile_step.sh $M/ev_step.txt $M/ev_step.out 2>&1)
      if [ -s $M/ev_step.out ]; then read -r i br orig < $M/ev_step.out; echo "READY step $st $br $orig"; else echo "SKIP step $st: $(tail -1 <<<"$out")"; fi
    done < $M/step_waits.txt
    # reductions we PRE-FILED before their parent merged (red_waits.txt: parentRid ourRid ourPR; user yes 29 Nov 00:03 UTC)
    while read -r pr rid ours; do
      [ -z "$pr" ] && continue; grep -qx "RED:$rid" $SEEN && continue
      grep -qx "reductions/$pr.lean" <<<"$files" || continue
      echo "RED:$rid" >> $SEEN
      if grep -qx "reductions/$rid.lean" <<<"$files"; then echo "SKIP red $rid: already on main"; continue; fi
      sp=$($M/samepr.sh $rid $ours 2>&1 | tail -1); if [[ $sp == SAMEPR* ]]; then echo "$sp reduction (pre-filed; re-run on the old PR; no Action needed)"; else echo "REDFAIL $rid #$ours: $sp"; fi
    done < $M/red_waits.txt
    # prebuilt pairs staged before their parent merges (pairs_at_merge.txt: parentRid parentBlob node stagedir)
    while read -r pr pb nd sd; do
      [ -z "$pr" ] && continue; grep -qx "PAIR:$sd" $SEEN && continue
      if ! grep -qx "reductions/$pr.lean" <<<"$files"; then
        # pre-filing approved (U12): announce each newly staged pair once while its parent is still pending
        grep -qx "PRE:$sd" $SEEN || { echo "PRE:$sd" >> $SEEN; echo "PREFILE $nd $sd (parent $pr pending: run fire_pair.sh, fire both Actions, add red_waits + step_waits)"; }
        continue
      fi
      echo "PAIR:$sd" >> $SEEN
      mb=$(git -C $PRR ls-tree refs/mon/head reductions/$pr.lean | awk '{print $3}')
      if [ "$mb" = "$pb" ]; then echo "PAIRREADY $nd $sd (run fire_pair.sh then fire both Actions)"; else echo "PAIRMISMATCH $nd: merged parent blob $mb differs from staged $pb"; fi
    done < $M/pairs_at_merge.txt
  else
    echo "fetch failed $(date -u +%H:%M)" >&2
  fi
  sleep 20
done
