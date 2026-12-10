#!/usr/bin/env python3
# Usage: python3 -I assemble.py PartB.lean PartC.lean proof-225762.lean [more proof files...]
# Replaces the MS9-PART-B / MS9-PART-C marker blocks of each proof file (in place) by the declarations of
# PartB.lean / PartC.lean that the proof file does not already declare (shared definitions are skipped).
import re, sys

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                  r'(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:(\[{]+)')

def chunks(part_text):
    lines = part_text.split('\n')
    s = next(i for i, l in enumerate(lines) if l.startswith('namespace '))
    e = max(i for i, l in enumerate(lines) if l.startswith('end '))
    body = lines[s + 1:e]
    out, cur, pending_doc = [], [], False
    for l in body:
        top = l and not l[0].isspace()
        if top and (l.startswith('/-') or DECL.match(l) or l.startswith('open ') or l.startswith('@[')):
            if not pending_doc and cur:
                out.append(cur); cur = []
            pending_doc = l.startswith('/--') or (l.startswith('@[') and not DECL.match(l))
            if l.startswith('/--') and not l.rstrip().endswith('-/'):
                pending_doc = True
        elif top and pending_doc:
            pending_doc = False
        cur.append(l)
        if l.rstrip().endswith('-/'):
            pass
        m = DECL.match(l)
        if m and top:
            pending_doc = False
    if cur: out.append(cur)
    return out

def name_of(ch):
    for l in ch:
        m = DECL.match(l)
        if m and l and not l[0].isspace():
            return m.group(1)
    return None

def declared(text):
    return {m.group(1) for l in text.split('\n') for m in [DECL.match(l)] if m}

def replace(text, tag, part_text):
    b, e = f'-- MS9-PART-{tag}-BEGIN', f'-- MS9-PART-{tag}-END'
    i, j = text.index(b), text.index(e)
    head = text[:i]; tail = text[j:]
    have = declared(head + tail)
    keep = [ch for ch in chunks(part_text) if (name_of(ch) is None or name_of(ch) not in have)]
    first = text[i:].split('\n', 1)[0]
    block = '\n'.join('\n'.join(ch).rstrip('\n') for ch in keep).strip('\n')
    return head + first + '\n' + block + '\n' + tail

pb, pc = open(sys.argv[1]).read(), open(sys.argv[2]).read()
for f in sys.argv[3:]:
    t = open(f).read()
    t = replace(t, 'B', pb)
    t = replace(t, 'C', pc)
    open(f, 'w').write(t)
    print('assembled', f)
