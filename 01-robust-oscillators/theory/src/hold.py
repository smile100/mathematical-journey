"""Continuous-kernel diagnostic for three piecewise constant implementations.
Compare only to continuous V. No claim of a certified numerical error or clock optimum.
"""
from pathlib import Path
import csv
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import minimize_scalar
from compare import continuous
from challenge import path
nodes,weights=leggauss(12)

def evaluate(record):
    w,z=np.sqrt([float(record[k]) for k in ('lam','mu')])
    T,rho,q,n=map(float,[record[k] for k in ('T','rho','q','n')]); n=int(n)
    ct=continuous(*[float(record[k]) for k in ('lam','mu','T','rho','q')])
    L,s,b,V=[float(ct[k]) for k in ('L','s','b','score')]
    assert ct['e']==ct['T']
    dt=T/n
    r=(np.arange(n)+.5)*dt
    Y=np.sin(z*r)/z
    t=np.clip(np.arange(1,n+1)-s/dt,0,1)
    W=Y*t
    p=np.clip((W.sum()/2-(np.cumsum(W[::-1])[::-1]-W))/Y,0,t)
    uc=p-.5*t
    ua=np.clip(np.arange(1,n+1)-b/dt,0,1)-.5*t
    us=(r>b).astype(float)-.5*(r>s).astype(float)
    res={k:record[k] for k in ('study','n','score')}
    for key,u in zip(['sample','average','corrected'],[us,ua,uc]):
        # Merge exactly equal consecutive command values.
        cuts=np.r_[0,np.flatnonzero(np.diff(u)!=0)+1,n]
        left,right,value=cuts[:-1]*dt,cuts[1:]*dt,u[cuts[:-1]]
        pos=left[value>0]
        assert len(pos) and np.all(right[value<0]<=min(pos)+1e-15)
        pivot=min(pos)
        def moment(v,sign):
            # Maximize integral K*u*gain for sign=1, minimize for sign=-1,
            # by using a clipped ramp rising (resp. falling) across the switch.
            def signed(k):
                slope=sign*L
                split=sorted([pivot+(1+delta-k)/slope for delta in (-rho,rho)])
                grid=np.unique(np.r_[left,right,np.clip(split,0,T)])
                a,b=grid[:-1],grid[1:]
                cmd=u[np.clip(np.floor((a+b)*.5/dt).astype(int),0,n-1)]
                x=(a+b)[:,None]/2+(b-a)[:,None]*nodes/2
                gain=np.clip(k+slope*(x-pivot),1-rho,1+rho)
                return -sign*np.dot(cmd*(b-a)/2,(gain*np.sin(v*x)/v)@weights)
            f=lambda theta:signed(1+theta*rho)
            sol=minimize_scalar(f,bounds=(-1.,1.),method='bounded',options={'xatol':1e-12})
            assert sol.success
            return -sign*min(sol.fun,f(-1.),f(1.))
        low=moment(w,-1)-moment(z,1)
        high=moment(w,1)-moment(z,-1)
        mx,my=[dt*np.sinc(v*dt/(2*np.pi))*np.dot(u,np.sin(v*r)/v) for v in (w,z)]
        slack=rho*(abs(mx)+abs(my))-abs(mx-my)
        res[key]=max(0.,low,-high)
        res[key+'_constant_slack']=slack
        res[key+'_ratio']=res[key]/V
        assert low<=high+1e-15 and res[key]<=V+2e-15
    return res

if __name__=='__main__':
    with (path/'clock.csv').open() as f: data=[evaluate(r) for r in csv.DictReader(f)]
    with (path/'hold.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(data[0]));writer.writeheader();writer.writerows(data)
    for key in ['sample','average','corrected']:
        vals=[r[key+'_ratio'] for r in data[5:]]
        slacks=[r[key+'_constant_slack'] for r in data[5:]]
        print(key,'extra hold/V min, median, max, zeros, constant overlaps, min slack',
              min(vals),np.median(vals),max(vals),vals.count(0),sum(s>=0 for s in slacks),min(slacks))
        print('selected',*[r[key+'_ratio'] for r in data[:5]])

