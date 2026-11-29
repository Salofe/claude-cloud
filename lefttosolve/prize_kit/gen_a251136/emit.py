import json, sys
d=json.load(open(sys.argv[1]))
B=d['B']; indeg=d['indeg']; T=d['T']
pos={c:i for i,c in enumerate(B)}
def pack(vals,w):
    x=0
    for i,v in enumerate(vals):
        assert 0<=v<2**w
        x|=v<<(w*i)
    return x
IDX=pack([pos[c]+1 if c in pos else 0 for c in range(6561)],11)
DV=pack(indeg,7)
VT=[pack(T[m],18) for m in range(11)]
out=[]
out.append('/-- Position plus one of each row code in the list of rows that have a predecessor (0: none). -/')
out.append('def IDX : ℕ := 0x%x' % IDX)
out.append('')
out.append('/-- In-degrees of the rows that have a predecessor, 7 bits each. -/')
out.append('def DV : ℕ := 0x%x' % DV)
for m in range(11):
    out.append('')
    out.append('/-- Values of the transfer table at step %d, 18 bits each. -/' % m)
    out.append('def V%d : ℕ := 0x%x' % (m, VT[m]))
open(sys.argv[2],'w').write('\n'.join(out)+'\n')
print(len('\n'.join(out)))
