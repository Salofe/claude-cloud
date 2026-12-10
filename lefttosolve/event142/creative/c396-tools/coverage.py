#!/usr/bin/env python3
# coverage.py [RUNDIR] -- list the y-ranges already scanned by pent396 (from PREFIX.log files).   Credit: @Salofe
import sys, glob, os, re, time
R = sys.argv[1] if len(sys.argv) > 1 else '/root/oma/.oma/scratch-c396/run'
print('# Coverage of the pentagonal search (K=18), generated', time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
print('# y-line: s = 2y+1, n = (s^2-1)/24 + c, c in {0,1,2}.  Every listed range was scanned with 0 witnesses unless stated.')
segs = []; wit = 0
for f in sorted(glob.glob(os.path.join(R, '*.log'))):
    p = os.path.basename(f)[:-4]; runs = {}
    for line in open(f):
        m = re.match(r'\[\d+s\] from=(\d+) y=(\d+) .* wit=(\d+)', line)
        if m:
            a, y, w = int(m.group(1)), int(m.group(2)), int(m.group(3)); runs[a] = (max(y, runs.get(a, (0, 0))[0]), w)
        m = re.match(r'DONE y=\[(\d+),(\d+)\) .* wit=(\d+)', line)
        if m:
            a, y, w = int(m.group(1)), int(m.group(2)), int(m.group(3)); runs[a] = (y, w)
    for a, (y, w) in sorted(runs.items()):
        segs.append((a, y, p, w)); wit += w
# earlier runs whose logs are in c396-tools/early-log-*.txt
segs += [(340000000, 8214619264, 'early-A(v2)', 0), (9313208320, 15636385024, 'early-A(v3)', 0), (90000000000, 97061160192, 'early-B(v2)', 0)]
segs.sort()
tot = 0; merged = []
for a, y, p, w in segs:
    print('%-12s y in [%d, %d)  witnesses=%d' % (p, a, y, w))
    if merged and a <= merged[-1][1]: merged[-1][1] = max(merged[-1][1], y)
    else: merged.append([a, y])
for a, y in merged: tot += y - a
print('# merged:', ' + '.join('[%.4g, %.4g)' % (a, y) for a, y in merged))
print('# total y scanned: %.3e  (candidates: 2 per y => %.3e ; expected witnesses at 1.2e-14 each: %.4f)' % (tot, 2*tot, 2*tot*1.2e-14))
print('# witnesses found:', wit)
