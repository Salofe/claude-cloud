import glob,sys,itertools,collections
K=int(sys.argv[1]) if len(sys.argv)>1 else 40   # max piece index
MAXS=int(sys.argv[2]) if len(sys.argv)>2 else 200
# rect: (w,h,mask,placements) placements: list of (k,x,y,w,h)
lib={}
def add(w,h,mask,pl):
    key=(w,h,mask)
    if key in lib: return False
    if w>MAXS or h>MAXS: return False
    lib[key]=pl; return True
for k in range(1,K+1):
    add(k+1,k,1<<k,[(k,0,0,k+1,k)]); add(k,k+1,1<<k,[(k,0,0,k,k+1)])
for k in range(1,K):
    # pieces k (k x k+1) and k+1 (k+1 x k+2) sharing side k+1
    # horizontal: height k+1: piece k as width k, piece k+1 as width k+2 -> (2k+2) x (k+1)
    add(2*k+2,k+1,(1<<k)|(1<<(k+1)),[(k,0,0,k,k+1),(k+1,k,0,k+2,k+1)])
    add(k+1,2*k+2,(1<<k)|(1<<(k+1)),[(k,0,0,k+1,k),(k+1,0,k,k+1,k+2)])
for fn in glob.glob('t*.txt'):
    for line in open(fn):
        if not line.startswith('S '): continue
        head,pl=line.split('|',1); parts=head.split(':')
        s=int(parts[0].split()[1]); ks=[int(x) for x in parts[1].split()]
        if max(ks)>K: continue
        P=[]
        for tok in pl.split():
            k,rest=tok.split('@'); x,y,wh=rest.split(','); w,h=wh.split('x')
            P.append((int(k),int(x),int(y),int(w),int(h)))
        m=0
        for k in ks: m|=1<<k
        add(s,s,m,P)
print('seed',len(lib),file=sys.stderr)
def shift(pl,dx,dy): return [(k,x+dx,y+dy,w,h) for (k,x,y,w,h) in pl]
def round_():
    items=list(lib.items())
    bydim=collections.defaultdict(list)
    for (w,h,m),pl in items: bydim[(w,h)].append((m,pl))
    new=0
    for (wA,hA,mA),plA in items:
        for (wB,hB,mB),plB in items:
            if mA&mB or hB>hA: continue
            W=wA+wB; a=wA; b=hA; c=hB
            if W>MAXS: continue
            for (wC,hC,mC),plC in items:
                if mC&(mA|mB): continue
                d=W-wC
                if d<a: continue
                H=c+hC
                if H>MAXS or H<b: continue
                Ds=bydim.get((d,H-b),[])
                if not Ds: continue
                cw,ch=d-a,b-c
                if cw==0 or ch==0:
                    Cs=[(0,[])] 
                else:
                    Cs=bydim.get((cw,ch),[])
                for mD,plD in Ds:
                    if mD&(mA|mB|mC): continue
                    for mE,plE in Cs:
                        if mE&(mA|mB|mC|mD): continue
                        m=mA|mB|mC|mD|mE
                        pl=plA+shift(plB,a,0)+shift(plC,d,c)+shift(plD,0,b)+shift(plE,a,c)
                        if add(W,H,m,pl): new+=1
    return new
for it in range(int(sys.argv[3]) if len(sys.argv)>3 else 1):
    n=round_(); print('round',it,'new',n,'lib',len(lib),file=sys.stderr)
sq=[(w,m,pl) for (w,h,m),pl in lib.items() if w==h]
print('squares',len(sq),file=sys.stderr)
import pickle; pickle.dump(lib,open('lib.pkl','wb'))
