import numpy as np
from scipy.integrate import solve_ivp
def rhs(t,x,F):
    return (np.roll(x,-1)-np.roll(x,2))*np.roll(x,1)-x+F
def lam(N):
    th=2*np.pi*np.arange(1,N)/N
    s=np.cos(th)-np.cos(2*th)
    return s.max(), s.min()
rng=np.random.default_rng(0)
for N in [4,5,8,12,36,40]:
    lp,lm=lam(N)
    row=[]
    for F in [0.5,1.0,1.2,1.5,2,3,4,6,8,-0.4,-0.8,-1.5,-3,-6]:
        x0=F+rng.normal(size=N)
        T0,T1=200,1200
        sol=solve_ivp(rhs,[0,T1],x0,args=(F,),method='DOP853',rtol=1e-9,atol=1e-11,dense_output=False,t_eval=np.linspace(T0,T1,40001))
        m=sol.y.mean(axis=0); M=m.mean()
        row.append((F,round(M,4)))
    print(N,'Fc+=%.4f Fc-=%.4f'%(1/lp,1/lm),row)
