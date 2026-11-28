import numpy as np, math
# Dickman rho on grid
du=1e-4; U=30.0; n=int(U/du)+1
u=np.arange(n)*du; rho=np.ones(n)
i1=int(1/du)
# u rho'(u) = -rho(u-1)  -> integrate
cum=0.0
for i in range(i1+1,n):
    rho[i]=rho[i-1]-du*rho[i-1-i1]/u[i-1]
I=np.cumsum(rho)*du   # int_0^u rho
eg=math.exp(0.5772156649)
print('int rho ~',I[-1],'e^gamma',eg,'rho(2)',rho[2*i1],1-math.log(2))
def intrho(a,b):
    return np.interp(b,u,I)-np.interp(a,u,I)
tot1=intrho(1,U)
def wt(theta):  # share among v>=1 of v>=1/theta-1
    th=np.asarray(theta)
    V=1/th-1
    return np.where(th>=0.5,1.0,intrho(np.minimum(V,U),U)/tot1)
th=np.linspace(1e-5,1,400001)
def G(c): return np.trapezoid(th**(-c)*wt(th),th)
for c in [0.0,0.3,0.45,0.6,0.8,0.9,0.95,0.99]:
    print(c,G(c))
lo,hi=0.01,0.999
for _ in range(60):
    mid=(lo+hi)/2
    if G(mid)<1: lo=mid
    else: hi=mid
print('self-similar exponent c with G(c)=1:',lo)
