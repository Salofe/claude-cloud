import numpy as np, math
cdf = np.load('/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/cdf_W100000.npy'); delta=1e-6
def F(y):
    s=np.asarray(y)/delta; i=np.floor(s).astype(np.int64); f=s-i
    return cdf[i]*(1-f)+cdf[i+1]*f
rng=np.random.default_rng(7)
ys=rng.uniform(0.3,1.5,200000)
ks=np.arange(2,15)
med=[];gm=[];q25=[];q75=[]
for k in ks:
    h=2.0**-k
    d=(F(ys+h)-F(ys))/h
    med.append(np.median(d)); gm.append(np.exp(np.mean(np.log(np.maximum(d,1e-9))))); q25.append(np.quantile(d,.25)); q75.append(np.quantile(d,.75))
    print(k, 'median %.4f geo-mean %.4f q25 %.4f q75 %.4f mean %.4f'%(med[-1],gm[-1],q25[-1],q75[-1],d.mean()))
x=ks*math.log(2)
for name,v in [('median',med),('geomean',gm)]:
    v=np.array(v)
    sl=np.polyfit(np.log(x[3:]),np.log(v[3:]),1)
    print(name,'log-log slope vs x=log(1/h), k>=5:',sl)
    print('  local slopes:',np.round(np.diff(np.log(v))/np.diff(np.log(x)),2))
