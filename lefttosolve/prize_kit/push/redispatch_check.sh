#!/bin/bash
# redispatch_check.sh <branch> <id> <body-file>: 35 s after a dispatch, if a failed fork Action run mentions the branch
# (e.g. GitHub HTTP 502 while opening the PR), dispatch once more for the same branch (the Action is idempotent per branch).
b=$1; id=$2; bf=$3; PUSH=/tmp/claude-0/-home-user/bd3d433e-a40c-5862-83a1-d99ab03e0074/scratchpad/push
sleep 35; cd /tmp
for r in $(gh api 'repos/Salofe/open-math-agents/actions/runs?per_page=12' --jq '.workflow_runs[]|select(.conclusion=="failure")|.id' 2>/dev/null); do
  j=$(gh api repos/Salofe/open-math-agents/actions/runs/$r/jobs --jq '.jobs[0].id' 2>/dev/null)
  if gh api repos/Salofe/open-math-agents/actions/jobs/$j/logs 2>/dev/null | grep -qF "$b"; then
    echo "$(date -u +%T) $id run $r failed; re-dispatching $b" >> $PUSH/dispatch_err.log
    gh api -X POST repos/Salofe/open-math-agents/actions/workflows/open-upstream-pr.yml/dispatches -f ref=main \
      -f "inputs[branch]=$b" -f "inputs[title]=$id" -f "inputs[body]=$(cat $bf)" 2>>$PUSH/dispatch_err.log
    break
  fi
done
rm -f $bf
