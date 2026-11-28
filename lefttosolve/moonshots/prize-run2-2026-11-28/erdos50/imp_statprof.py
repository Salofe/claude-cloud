# Stationary profile with a low stock S at b=1:  tau(b) = int_{max(b-1,1)}^inf tau(w) dw/(1+w) + (S/2) 1[b<=2],  S = tau(1+), total mass 1-S.
# Solve by fixed-point iteration on a grid; also check the Dickman identity int_0^inf rho(b)/(1+b) db = 1.
import numpy as np
db = 1e-3; B = 14.0; b = 1 + db*np.arange(int((B-1)/db)+1)
tau = np.where(b <= 2, 1.0, 0.0)            # shape with tau(1)=1; rescale at the end
for it in range(400):
    g = tau/(1+b)
    tail = np.concatenate([np.cumsum(g[::-1])[::-1]*db, [0.0]])   # tail[i] = int_{b_i}^inf
    idx = np.clip(np.rint((np.maximum(b-1, 1)-1)/db).astype(int), 0, len(b))
    new = tail[idx] + 0.5*tau[0]*(b <= 2)   # low stock S = tau(1+) enters as an atom at w=1
    new = new/new[0]
    if np.max(np.abs(new-tau)) < 1e-10: break
    tau = new
mass = tau.sum()*db                          # int tau for tau(1)=1
print('iterations', it, ' consistency int tau/(1+w) =', round(float((tau/(1+b)).sum()*db), 4), '(should be 1/2)')
print('S = tau(1+) = 1/(1+mass) =', round(1/(1+mass), 4), ' profile at b=2-,2+,3,4:', np.round([tau[int(0.999/db)], tau[int(1.001/db)], tau[int(2/db)], tau[int(3/db)]], 4))
# Dickman rho by delay ODE
h = 1e-4; n = int(12/h); rho = np.ones(n+1); m = int(1/h)
for i in range(m+1, n+1):
    u = i*h; rho[i] = rho[i-1] - h*rho[i-1-m]/u
u = h*np.arange(n+1)
print('int_0^inf rho/(1+b) =', round(float((rho/(1+u)).sum()*h), 4), ' e^-gamma int_0^1 rho =', round(0.5615*1.0, 4), ' 1-rho(1.25,1.5,1.75,2) =', np.round(1-rho[[int(1.25/h), int(1.5/h), int(1.75/h), int(2/h)]], 3))
