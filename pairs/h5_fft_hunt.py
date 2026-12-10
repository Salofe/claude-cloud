import numpy as np, sys, math
N=int(sys.argv[2]); which=sys.argv[1]
def ind(vals):
    a=np.zeros(N,dtype=np.float64)
    v=np.array([x for x in vals if 0<=x<N],dtype=np.int64)
    np.add.at(a,v,1.0); return a
def conv(a,b):
    L=1<<int(math.ceil(math.log2(2*N)))
    fa=np.fft.rfft(a,L); fa*=np.fft.rfft(b,L); r=np.fft.irfft(fa,L)[:N]
    return np.rint(r).astype(np.int64)
def addsparse(c,vals):
    out=np.zeros(N,dtype=np.int64)
    for s in vals:
        if s<N: out[s:]+=c[:N-s]
    return out
if which=='270516':
    tri=[y*(y+1)//2 for y in range(int(math.isqrt(2*N))+2)]
    zs=[z*(3*z+2) for z in range(-int(math.isqrt(N))-2,int(math.isqrt(N))+2)]
    c=conv(ind(tri),ind(zs))
    xs=[x**3*(x+1) for x in range(0,200) if x**3*(x+1)<N]
    a=addsparse(c,xs)
    ones=np.nonzero(a<=1)[0]; print('a<=1 n>1428:',[(int(n),int(a[n])) for n in ones if n>1428][:50])
elif which=='270488':
    sq=[x*x for x in range(int(math.isqrt(N))+2)]
    pr=[y*(y+1) for y in range(int(math.isqrt(N))+2)]
    c=conv(ind(sq),ind(pr))
    zs=[z*(z*z+1) for z in range(0,1000) if z*(z*z+1)<N]
    a=addsparse(c,zs)
    ones=np.nonzero(a<=1)[0]; print('a<=1:',[(int(n),int(a[n])) for n in ones][:60])
elif which=='260418':
    y4=[4*y*y for y in range(1,int(math.isqrt(N))+2)]
    z2=[z*z for z in range(1,int(math.isqrt(N))+2)]
    c=conv(ind(y4),ind(z2))
    xs=[4*x**4 for x in range(0,200) if 4*x**4<N]
    a=addsparse(c,xs)
    m=np.arange(5,N,12); vals=a[m]; idx=np.nonzero(vals<=1)[0]
    print('n with a<=1:',[(int(i),int(vals[i])) for i in idx][:60])
# margin: min count in top window
print('min count in [N/2,N):', int(a[N//2:].min()) if which!='260418' else int(vals[len(vals)//2:].min()))
