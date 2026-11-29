# Reproduce: validation + step counts. Usage: nice -n 15 python3 report.py [--k10]
import sys, time, subprocess
sys.path.insert(0,'..')
import hyb7, brute, proto3
from math import gcd
def is_pp(q): return hyb7.is_pp(q)
FIX={'pv':1,'om':1,'twe':1,'wheel':1,'fixed':{2:100}}            # recommended for k<=9
ADA={'pv':1,'om':1,'twe':1,'wheel':1,'tdf':0.3,'pvw':3}            # recommended for k=10
def norm(sols): return sorted(sorted(x) for x in sols if all(is_pp(t) for t in x))
print('== k<=6: brute force (plain sorted search, coprime integers, then prime-power filter) vs new rules')
for k in range(2,7):
    b=sorted(sorted(x) for x in brute.search(k) if all(is_pp(t) for t in x))
    for name,cfg in (('FIX',FIX),('ADA',ADA)):
        s=hyb7.run(k,cfg); print(' k',k,name,'brute',b,'new',norm(s.sols),'match',b==norm(s.sols),'steps',s.steps)
print('== k=7,8: GV+TW prototype vs new rules (prime-power solutions)')
for k in (7,8):
    p=proto3.S(['gv','tw']); p.lev(k,1,2,2,1,[])
    for name,cfg in (('FIX',FIX),('ADA',ADA)):
        s=hyb7.run(k,cfg); print(' k',k,name,'proto',norm(p.sols),'new',norm(s.sols),'steps proto',p.steps,'new',s.steps)
print('== guided k=12 (known UPN 2^18*3*5^4*7*11*13*19*37*79*109*157*313) and k=5 (87360)')
for sol in ([3,7,11,13,19,37,79,109,157,313,625,262144],[3,5,7,13,64]):
    G=set(sol)
    for name,cfg in (('FIX',FIX),('ADA',ADA)):
        orig=hyb7.S.lev
        def lev(s,j,P,m,D,sv,a,ch,orig=orig):
            if not set(ch)<=G: return
            return orig(s,j,P,m,D,sv,a,ch)
        hyb7.S.lev=lev
        s=hyb7.run(len(sol),cfg); hyb7.S.lev=orig
        print(' ',name,'found' if sorted(sol) in s.sols else 'MISSING',sol)
print('== step counts')
ks=[7,8,9]+([10] if '--k10' in sys.argv else [])
for k in ks:
    for name,cfg in (('FIX',FIX),('ADA',ADA)):
        if k==10 and name=='FIX': continue
        s=hyb7.run(k,cfg)
        print(' k',k,name,'total',s.steps,'sols',s.sols,'%.1fs'%s.t)
        print('   ',dict(sorted(s.lv.items())),s.cnt)
