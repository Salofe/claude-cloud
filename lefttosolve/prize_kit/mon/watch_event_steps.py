#!/usr/bin/env python3
# Poll the event trees on lefttosolve.com and print one line per change that matters:
#   NEWSTEP <points> <step id> by <reduction author> (PR <n>)   new step worth >= MINPTS
#   SOLVED  <points> <step id>                                   a step became solved
# Usage: python3 -I watch_event_steps.py [minpts] [interval_seconds] [handle]
#   with a handle, only steps of reductions by that account are reported (less noise)
import json, sys, time, urllib.request
ROOTS = ["Erdos142.erdos_142.variants.lower", "Erdos1052.erdos_1052", "Erdos396.erdos_396",
         "Erdos101.erdos_101", "Erdos643.erdos_643.parts.ii"]
MINPTS = int(sys.argv[1]) if len(sys.argv) > 1 else 11
INTERVAL = int(sys.argv[2]) if len(sys.argv) > 2 else 90
ONLY = sys.argv[3] if len(sys.argv) > 3 else None
def fetch(root):
    req = urllib.request.Request("https://lefttosolve.com/api/problems/" + root,
                                 headers={"User-Agent": "event-step-watcher"})
    with urllib.request.urlopen(req, timeout=40) as r:
        return json.load(r).get("steps", [])
seen = {}
first = True
while True:
    for root in ROOTS:
        try:
            steps = fetch(root)
        except Exception as e:
            print("FETCHERR %s %s" % (root, str(e)[:80]), file=sys.stderr, flush=True)
            continue
        for s in steps:
            sid = s.get("id"); pts = s.get("points") or 0; solved = bool(s.get("solved"))
            pr = (s.get("reduction_pr") or "").rsplit("/", 1)[-1]
            if ONLY and s.get("reduction_by") != ONLY:
                seen[sid] = solved
                continue
            if sid not in seen:
                if not first and pts >= MINPTS:
                    print("NEWSTEP %s %s by %s (PR %s)%s" % (pts, sid, s.get("reduction_by"), pr,
                          " SOLVED" if solved else ""), flush=True)
            elif solved and not seen[sid]:
                if pts >= MINPTS:
                    print("SOLVED %s %s" % (pts, sid), flush=True)
            seen[sid] = solved
        time.sleep(2)
    first = False
    time.sleep(INTERVAL)
