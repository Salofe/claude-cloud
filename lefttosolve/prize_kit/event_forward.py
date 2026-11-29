#!/usr/bin/env python3
"""Verify snipe deliverables before forwarding them to the filing session.

Usage: python3 -I event_forward.py [--all]
For every marker lefttosolve/event142/READY-<step id>.txt whose content is '<reduction PR> <reduction id>' and that is
not yet listed in lefttosolve/event142/snipes/forwarded.txt, check:
  - the proof file exists in event142/snipes/ and equals /root/oma/proofs/<step id>.lean,
  - a verdict JSON for that file under /root/oma/.oma/ says accepted,
  - provenance: share of substantive lines (>= 35 chars) that also occur in third-party files of the same problem
    (/root/oma/reductions and /root/oma/proofs, excluding files credited to Salofe and the file itself).
Prints one line per step: OK/BAD, step id, reduction PR, lines, overlap. Appends OK ids to forwarded.txt.
"""
import glob, json, os, re, sys
EV = '/home/user/claude-cloud/lefttosolve/event142'
OMA = '/root/oma'
norm = lambda l: re.sub(r'\s+', ' ', l.strip())
done_path = EV + '/snipes/forwarded.txt'
done = set(open(done_path).read().split()) if os.path.exists(done_path) else set()
verdicts = {}
for v in glob.glob(OMA + '/.oma/verdict-*.json'):
    try:
        d = json.load(open(v))
        if d.get('verdict') == 'accepted':
            verdicts[d.get('file')] = v
    except Exception:
        pass
for m in sorted(glob.glob(EV + '/READY-*.txt')):
    sid = os.path.basename(m)[len('READY-'):-len('.txt')]
    txt = open(m).read().split()
    if len(txt) < 2 or not txt[0].isdigit():
        continue  # our own reductions' markers are empty
    if sid in done and '--all' not in sys.argv:
        continue
    pr, rid = txt[0], txt[1]
    f = f'{EV}/snipes/{sid}.lean'
    g = f'{OMA}/proofs/{sid}.lean'
    problems = []
    if not os.path.exists(f): problems.append('no file in snipes/')
    elif not os.path.exists(g) or open(f).read() != open(g).read(): problems.append('differs from checked file')
    if f'proofs/{sid}.lean' not in verdicts: problems.append('no accepted verdict')
    share = -1.0; nlines = 0
    if os.path.exists(f):
        src = open(f).read()
        if re.search(r'OMA\.R_[A-Za-z0-9_]+\.(?!H\d)', src.replace(f'OMA.R_{re.sub(r"[^A-Za-z0-9]", "_", rid)}.H', 'OMA.R_X.H')):
            problems.append('mentions a name in a reduction namespace (check by hand)')
        ours = set(l for l in (norm(x) for x in src.split('\n')) if len(l) >= 35 and not l.startswith('--'))
        nlines = len(src.split('\n'))
        prob = sid.split('.')[0]
        hit = set()
        for t in glob.glob(f'{OMA}/reductions/{prob}*.lean') + glob.glob(f'{OMA}/proofs/{prob}*.lean'):
            if t == g: continue
            body = open(t, errors='replace').read()
            if 'Credit: @Salofe' in body[:600]: continue
            s = set(norm(l) for l in body.split('\n'))
            hit |= (ours & s)
        share = 100 * len(hit) / max(1, len(ours))
        if share >= 10: problems.append('overlap >= 10%')
    tag = 'OK ' if not problems else 'BAD'
    print(f'{tag} {sid} | reduction #{pr} {rid} | {nlines} lines | overlap {share:.1f}% | {"; ".join(problems)}')
    if not problems:
        with open(done_path, 'a') as fh: fh.write(sid + '\n')
