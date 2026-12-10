# apply_reviews.py <workflow output json>: two 'genuine' votes -> REVIEWED-OK in stage/<id>/meta.json notes;
# anything else -> held.txt (needs the user's OK) + review_gap.txt with the reasons.
import json, sys, os, time
P = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(sys.argv[1]))
res = d.get('result', d)
held = set(l.strip() for l in open(P + '/held.txt')) if os.path.exists(P + '/held.txt') else set()
now = time.strftime('%H:%M', time.gmtime())
for it in res:
    i = it['id']; vs = [v.get('verdict') for v in it.get('votes', []) if v]
    mp = P + '/stage/%s/meta.json' % i
    pf = P + '/stage/%s/proof.lean' % i
    if os.path.exists(pf) and 'OMA.disproof' not in open(pf).read():
        print('SKIP-PROOF', i, vs, '(positive proof: no disproof review needed)'); continue
    if len(vs) >= 2 and all(v == 'genuine' for v in vs):
        m = json.load(open(mp))
        m['notes'] = (str(m.get('notes', '')) + ' REVIEWED-OK (two skeptical reviews: genuine falsity, %s UTC)' % now).strip()
        json.dump(m, open(mp, 'w'), indent=1)
        print('OK', i)
    else:
        if i not in held:
            open(P + '/held.txt', 'a').write(i + '\n'); held.add(i)
        with open(P + '/review_gap.txt', 'a') as f:
            f.write('%s %s %s\n' % (i, '/'.join(map(str, vs)), ' || '.join((v.get('reason') or '')[:300] for v in it.get('votes', []) if v)))
        print('HELD', i, vs)
