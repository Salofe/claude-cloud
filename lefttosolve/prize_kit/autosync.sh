#!/usr/bin/env bash
# Commit and push everything under lefttosolve/ (plus CLAUDE.md and .gitattributes) on the record branch, safely
# alongside other writers. A conflicted rebase is aborted (never left half done) and reported on stderr.
# Usage: autosync.sh [message]   (one shot)   |   autosync.sh --loop [seconds]   (repeat until killed)
BR=claude/charming-wright-zjra4p
LOCK=/tmp/claude-0/-home-user-claude-cloud/4f778c91-3c22-566e-a5d1-dc6957726f84/scratchpad/gitsync.lock
once() {
  cd /home/user/claude-cloud || return 1
  exec 9>"$LOCK"; flock 9
  if [ -d .git/rebase-merge ] || [ -d .git/rebase-apply ]; then echo "autosync: rebase in progress, skipping" >&2; flock -u 9; return 1; fi
  git add -A lefttosolve CLAUDE.md .gitattributes 2>/dev/null
  if ! git diff --cached --quiet; then
    git commit -q -m "${1:-Event work in progress: agent files, notes and logs}

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AHP11hHazbPFtFma7YZsCv"
  fi
  if [ -n "$(git log origin/$BR..HEAD --oneline 2>/dev/null | head -1)" ] || ! git diff --quiet HEAD "origin/$BR" 2>/dev/null; then
    git pull -q --rebase --autostash origin "$BR" 2>/dev/null
    if [ -d .git/rebase-merge ] || [ -d .git/rebase-apply ]; then
      echo "autosync: CONFLICT while rebasing onto origin/$BR, rebase aborted; resolve by hand" >&2
      git rebase --abort 2>/dev/null; flock -u 9; return 1
    fi
    git push -q origin "$BR" 2>/dev/null || { git pull -q --rebase --autostash origin "$BR" 2>/dev/null; git push -q origin "$BR" 2>/dev/null; }
  fi
  flock -u 9
}
if [ "$1" = "--loop" ]; then
  while true; do once; sleep "${2:-60}"; done
else
  once "$1"
fi
