# missed_refiles.py: our open exact-id proof PRs (recent_ours.tsv) whose statement is ALREADY on main, no proof on
# main, no -pN re-file of ours, and our PR was opened before the statement merged (so CI rejected it). Prints
# "id ourPR stmtPR merged_at rival_after_merge" and writes missed.txt (id ourPR) for ids with no post-merge rival.
import sys, re, json, subprocess, time
M = sys.argv[1]
proofs = set(open(f'{M}/main_proofs.txt').read().split()); stm = set(open(f'{M}/main_statements.txt').read().split())
own = set(open(f'{M}/../own_statement_ids.txt').read().split())
titles = {}
for l in open(f'{M}/recent_ours.tsv'):
    n, t = l.rstrip('\n').split('\t'); titles.setdefault(t, []).append(int(n))
ID = re.compile(r'^(oeis-a\d+|mo-\d+|mse-\d+|opg-[\w-]+|arxiv-[\w.]+|wp-[\w-]+|lit-[\w-]+)$')
cands = []
for t, ns in titles.items():
    if not ID.match(t) or t in own or t in proofs or t not in stm: continue
    if any(re.fullmatch(re.escape(t) + r'-p\d+', x) for x in titles): continue
    cands.append((t, min(ns)))
out = []
for t, ours in sorted(cands):
    q = f'repo:lefttosolve2/open-math-agents is:pr in:title {t}'
    r = subprocess.run(['gh', 'api', '-X', 'GET', 'search/issues', '-f', f'q={q}', '-f', 'per_page=50',
                        '--jq', '[.items[] | {n:.number,u:.user.login,s:.state,t:.title,c:.created_at,x:.closed_at}]'],
                       capture_output=True, text=True)
    time.sleep(2.2)
    try: items = json.loads(r.stdout or '[]')
    except Exception: items = []
    mine = [i for i in items if i['u'] == 'Salofe' and i['t'] == t]
    st = [i for i in items if i['s'] == 'closed' and i['x'] and i['u'] != 'Salofe' and i['t'] in (t, f'statement: {t}')]
    if not st:
        print('?', t, ours, 'no closed statement PR found'); continue
    merged = min(i['x'] for i in st)
    our_c = min((i['c'] for i in mine), default='')
    rivals = [f"#{i['n']}:{i['u']}" for i in items if i['s'] == 'open' and i['u'] != 'Salofe' and i['t'] == t and i['c'] > merged]
    before = bool(our_c) and our_c < merged
    print(('MISSED' if before and not rivals else ('LOST' if before else 'ok-after')), t, ours, f"stmt#{st[0]['n']}", merged, ' '.join(rivals))
    if before and not rivals: out.append(f'{t} {ours}')
open(f'{M}/missed.txt', 'w').write(''.join(x + '\n' for x in out))
print(len(out), 'missed re-files with no post-merge rival')
