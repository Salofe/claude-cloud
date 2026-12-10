#!/bin/bash
# stmt_watch4.sh: git-based merge watcher. Polls `git ls-remote` for upstream main every ~1.5 s; on a new sha, fetches
# main tree-only into a private bare clone, lists statements/ reductions/ proofs/, and diffs against the previous listing.
# Waiting ids (stmt_waits.txt minus filed/lost) whose statement (or step reduction) appeared fire file_fast.sh at once
# with FF_ST = the merged file text. A new proofs/<id>.lean for a waiting id means a rival's proof merged: mark lost.
PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
W=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/wclone.git
URL=https://github.com/lefttosolve2/open-math-agents.git
export LC_ALL=C
prev=$(git -C $W rev-parse refs/heads/main)
git -C $W ls-tree --name-only $prev statements/ reductions/ proofs/ | sort > $PUSH/.tree5_prev
declare -A fired
echo "WATCH5 start main=${prev:0:10} $(wc -l < $PUSH/.tree5_prev) paths $(date -u +%H:%M:%S)"
while true; do
  # two staggered ls-remote probes (one can hang on the proxy); first non-empty answer wins
  sha=$(timeout 3 git ls-remote $URL refs/heads/main 2>/dev/null | cut -f1)
  if [ -z "$sha" ]; then echo "$(date -u +%H:%M:%S) ls-remote timeout" >> $PUSH/watch4.log; sha=$(timeout 3 git ls-remote $URL refs/heads/main 2>/dev/null | cut -f1); fi
  if [ -n "$sha" ] && [ "$sha" != "$prev" ]; then
    t0=$(date +%s.%N)
    timeout 90 git -C $W fetch -q --depth=1 --filter=blob:none origin +refs/heads/main:refs/heads/main 2>/dev/null
    new=$(git -C $W rev-parse refs/heads/main)
    if [ "$new" != "$prev" ]; then
      git -C $W ls-tree --name-only $new statements/ reductions/ proofs/ | sort > $PUSH/.tree5_new
      comm -13 $PUSH/.tree5_prev $PUSH/.tree5_new > $PUSH/.tree5_added
      ft=$(echo "$(date +%s.%N) - $t0" | bc | cut -c1-5)
      echo "$(date -u +%H:%M:%S) main ${new:0:10} fetch ${ft}s +$(wc -l < $PUSH/.tree5_added)" >> $PUSH/watch4.log
      while read -r id spr; do
        [ -z "$id" ] && continue; [ -n "${fired[$id]}" ] && continue
        grep -qx "$id" $PUSH/filed.txt $PUSH/lost.txt 2>/dev/null && continue
        case "$id" in *.R[0-9]*.H[0-9]*) path=reductions/${id%.H*}.lean;; *) path=statements/$id.lean;; esac
        if grep -qxF "proofs/$id.lean" $PUSH/.tree5_added; then echo "RIVAL-PROOF-MERGED $id $(date -u +%H:%M:%S)"; echo "$id" >> $PUSH/lost.txt; fired[$id]=1; continue; fi
        if grep -qxF "$path" $PUSH/.tree5_added; then
          fired[$id]=1
          bsha=$(git -C $W ls-tree $new -- $path | awk '{print $3}')
          rs=$PUSH/stage/$id/rival_statement.lean
          if [ -f $rs ] && [ "$bsha" = "$(git hash-object $rs)" ]; then cp $rs $PUSH/.st_$id
          else
            alt=""; for a in $PUSH/stage/$id/alt_*/; do [ -f $a/rival_statement.lean ] && [ "$bsha" = "$(git hash-object $a/rival_statement.lean)" ] && alt=$a && break; done
            if [ -n "$alt" ]; then cp $PUSH/stage/$id/proof.lean $PUSH/stage/$id/proof_main_backup.lean; cp $alt/proof.lean $PUSH/stage/$id/proof.lean; cp $alt/rival_statement.lean $rs; cp $rs $PUSH/.st_$id; echo "ALT-SWAP $id -> $alt"
            else git -C $W show $new:$path > $PUSH/.st_$id 2>/dev/null; fi
          fi
          echo "MERGED4 $id (main ${new:0:10}, fetch ${ft}s) $(date -u +%H:%M:%S)"
          (FF_ST=$PUSH/.st_$id bash $PUSH/file_fast.sh "$id" 2>&1 | grep -E '^(FILED|SKIP|FAIL|INFO)' | sed 's/^/  /') &
        fi
      done < <(awk 'NF>=2' $PUSH/stmt_waits.txt)
      mv $PUSH/.tree5_new $PUSH/.tree5_prev; prev=$new
    fi
  fi
  sleep 1
done
