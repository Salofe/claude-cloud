#!/bin/bash
# redispatch_check.sh <branch> <id> <body-file>: poll the fork Action runs for up to 8 min after a dispatch. When the run
# for this branch completes: success -> done; failure (e.g. GitHub HTTP 502 while opening the PR) -> dispatch once more
# for the same branch (the Action is idempotent per branch). Runs can sit queued for minutes, so a fixed short sleep misses them.
b=$1; id=$2; bf=$3; PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
cd /tmp
seen=""
for t in $(seq 1 24); do
  sleep 20
  for r in $(gh api 'repos/Salofe/open-math-agents/actions/runs?per_page=12' --jq '.workflow_runs[]|select(.status=="completed")|"\(.id):\(.conclusion)"' 2>/dev/null); do
    rid=${r%%:*}; c=${r#*:}
    case " $seen " in *" $rid "*) continue;; esac
    j=$(gh api repos/Salofe/open-math-agents/actions/runs/$rid/jobs --jq '.jobs[0].id' 2>/dev/null)
    if gh api repos/Salofe/open-math-agents/actions/jobs/$j/logs 2>/dev/null | grep -qF "$b"; then
      if [ "$c" = success ]; then rm -f $bf; exit 0; fi
      echo "$(date -u +%T) $id run $rid $c; re-dispatching $b" >> $PUSH/dispatch_err.log
      gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
        -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$(cat $bf)" 2>>$PUSH/dispatch_err.log
      rm -f $bf; exit 0
    fi
    seen="$seen $rid"
  done
done
rm -f $bf
