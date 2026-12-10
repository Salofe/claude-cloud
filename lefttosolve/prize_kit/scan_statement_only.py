#!/usr/bin/env python3
"""Find rival statement-only PRs upstream (a statement whose author filed no proof): the live pool for
plan-then-build proofs that are filed the moment the statement merges.

usage: python3 -I scan_statement_only.py <since ISO time, e.g. 2026-12-10T03:00:00Z> [known_ids.json ...]

Looks at open PRs created since the given time whose title starts with "Statement" or "[batch]". For batch PRs it
fetches the PR head (blob-less, depth 1) into /root/rivalchk/repo and reports ids that have statements/<id>.lean in
the PR but no proofs/<id>.lean. Ids present in any known_ids.json (a list, or a dict of lists of [id, pr]) are
marked known. Needs gh (search API) and git; about 2.5 s per search page and 2 s per PR fetch.
Prints one JSON line per candidate: {"id", "pr", "user", "created", "title", "known"}.
"""
import json, os, re, subprocess, sys, time

REPO = 'lefttosolve2/open-math-agents'
CLONE = '/root/rivalchk/repo'
MAIN_STATEMENTS = '/root/oma2/statements'      # a recent clone of upstream main, if present


def search(q):
    out = []
    for pg in range(1, 11):
        p = subprocess.run(['gh', 'api', '-X', 'GET', 'search/issues', '-f', f'q=repo:{REPO} {q}',
                            '-f', 'per_page=100', '-f', f'page={pg}'], capture_output=True, text=True)
        try:
            items = json.loads(p.stdout).get('items', [])
        except Exception:
            break
        out += [(it['number'], it['created_at'], it['user']['login'], it['title']) for it in items]
        if len(items) < 100:
            break
        time.sleep(2.4)
    time.sleep(2.4)
    return out


def known_ids(paths):
    known = set()
    for p in paths:
        d = json.load(open(p))
        if isinstance(d, dict):
            for v in d.values():
                if isinstance(v, list):
                    known |= {x[0] if isinstance(x, list) else x for x in v}
            known |= set(d.keys())
        else:
            known |= {x[0] if isinstance(x, list) else x for x in d}
    return known


def main():
    since = sys.argv[1]
    known = known_ids(sys.argv[2:])
    if not os.path.isdir(CLONE + '/.git'):
        os.makedirs(CLONE, exist_ok=True)
        subprocess.run(['git', 'init', '-q', CLONE])
        subprocess.run(['git', '-C', CLONE, 'remote', 'add', 'up', f'https://github.com/{REPO}.git'])
    on_main = set(os.listdir(MAIN_STATEMENTS)) if os.path.isdir(MAIN_STATEMENTS) else set()
    idre = re.compile(r'\b((?:mo|mse|oeis-a|arxiv|wp|opg|erdos|aist|wpc)-?[0-9][0-9a-z.\-]*)')
    seen = set()
    for n, cr, u, t in search(f'is:pr is:open in:title statement created:>={since}'):
        m = re.match(r'(?i)statement\s*:\s*(\S+)', t)
        if m and u != 'Salofe':
            i = m.group(1)
            seen.add((i, n))
            print(json.dumps({'id': i, 'pr': n, 'user': u, 'created': cr, 'title': t[:90], 'known': i in known}))
    for n, cr, u, t in search(f'is:pr is:open in:title batch created:>={since}'):
        if u == 'Salofe' or not t.lower().startswith('[batch]'):
            continue
        ids = {i.rstrip('.,') for i in idre.findall(t) if not re.search(re.escape(i.rstrip('.,')) + r'\.R\d', t)}
        ids = {i for i in ids if i + '.lean' not in on_main}
        if not ids:
            continue
        subprocess.run(['timeout', '90', 'git', '-C', CLONE, 'fetch', '-q', '--depth', '1', '--filter=blob:none',
                        'up', f'pull/{n}/head:refs/pr/{n}'], capture_output=True)
        for i in sorted(ids):
            has_s = subprocess.run(['git', '-C', CLONE, 'cat-file', '-e', f'refs/pr/{n}:statements/{i}.lean'],
                                   capture_output=True).returncode == 0
            has_p = subprocess.run(['git', '-C', CLONE, 'cat-file', '-e', f'refs/pr/{n}:proofs/{i}.lean'],
                                   capture_output=True).returncode == 0
            if has_s and not has_p and (i, n) not in seen:
                print(json.dumps({'id': i, 'pr': n, 'user': u, 'created': cr, 'title': t[:90], 'known': i in known}))


if __name__ == '__main__':
    main()
