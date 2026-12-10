import sys
sys.setrecursionlimit(10000)
def count(n,k,S,vals=(0,1,4),collect=False):
    cells=[(i,j) for i in range(n) for j in range(n)]
    blocks=[(r,c) for r in range(n-k+1) for c in range(n-k+1)]
    inb={cell:[b for b in blocks if b[0]<=cell[0]<b[0]+k and b[1]<=cell[1]<b[1]+k] for cell in cells}
    last={}
    for b in blocks: last[b]=(b[0]+k-1,b[1]+k-1)
    x={}
    bs={b:0 for b in blocks}
    res=[0]; sols=[]
    def nb(i,j):
        for di,dj in ((0,1),(1,0),(0,-1),(-1,0)):
            a,b=i+di,j+dj
            if 0<=a<n and 0<=b<n: yield (a,b)
    def okcell(c):
        return any(x[q]==x[c] for q in nb(*c))
    def rec(idx):
        if idx==len(cells):
            if all(okcell(c) for c in cells[-n-1:]):
                res[0]+=1
                if collect: sols.append(dict(x))
            return
        c=cells[idx]
        for v in vals:
            if any(bs[b]+v>S for b in inb[c]): continue
            x[c]=v
            for b in inb[c]: bs[b]+=v
            good=all(bs[b]==S for b in inb[c] if last[b]==c)
            # check cell above-left whose neighbors all decided: cell (i-1,j)
            i,j=c
            if good and i>=1 and not okcell((i-1,j)): good=False
            if good: rec(idx+1)
            for b in inb[c]: bs[b]-=v
            del x[c]
    rec(0)
    return (res[0],sols) if collect else res[0]
if __name__=='__main__':
    for n in range(5,10):
        print(n,count(n,n-3,4),flush=True)
