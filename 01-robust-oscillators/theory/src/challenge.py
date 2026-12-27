"""Independent stress suite. Only the sampled timing rule uses the contact solver.
All LPs use the same midpoint grid. A Y-null input has a zero nominal high response.
The free scalar in the LP is the multiplier of that equality, not a gain.
No node is forced to coincide with a switch. No cuts from the certificate enter the LP.
"""
from pathlib import Path
from collections import Counter
import math, csv
from time import perf_counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import eye, block_diag, diags, vstack, hstack, csr_matrix
from compare import continuous

path = Path(__file__).resolve().parents[1] / 'results'
tol = dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10)
def lp(cost,A,rhs,bounds):
    out=linprog(cost,A_ub=A,b_ub=rhs,bounds=bounds,method='highs-ds',options=tol)
    if not out.success: raise RuntimeError(out.message)
    assert (A@out.x-rhs).max()<2e-8
    return out

def test(ct,n):
    w,z=np.sqrt([float(ct[k]) for k in ('lam','mu')])
    T,rho,L,s,b,R=[float(ct[k]) for k in ('T','rho','L','s','b','R')]
    h=T/n
    r=(np.arange(n)+0.5)*h
    X,Y=np.sin(w*r)/w,np.sin(z*r)/z
    scale=1e-3
    a=1-rho
    d=diags([-np.ones(n-1),np.ones(n-1)],[0,1],shape=(n-1,n))
    D=vstack([d,-d],format='csr')
    A=block_diag([D,D],format='csr')
    rhs=np.full(4*(n-1),h*L/scale)
    bd=[(0,2*rho/scale)]*(2*n)
    M=hstack([diags(X),-diags(Y)],format='csr')
    const=(X-Y)*a/scale
    # Independent fixed-command primal. The interval of payoffs lies between
    # its min and max; this accepts either uniform orientation.
    def fixed(u):
        assert max(abs(u)) <= .50000001
        v=M.T@u
        low=lp(v,A,rhs,bd).fun+u@const
        neg=lp(-v,A,rhs,bd).fun-u@const
        return max(0.,low,neg)*scale*h
    # Distance to the unrestricted origin or to span(Y). The dual variable
    # recovers a maximizing command. Verify its guarantee by the fixed primal.
    def opt(null):
        B=hstack([M,csr_matrix(Y[:,None])],format='csr') if null else M
        k=B.shape[1]
        AA=vstack([hstack([B,-eye(n)]), hstack([-B,-eye(n)]),
            hstack([A,csr_matrix((A.shape[0],k-n))])],format='csr')
        cc=np.r_[np.zeros(k),np.ones(n)]
        sol=lp(cc,AA,np.r_[-const,const,rhs],bd+([(None,None)] if null else [])+[(0,None)]*n)
        u=(sol.ineqlin.marginals[n:2*n]-sol.ineqlin.marginals[:n])/2
        gap=abs(fixed(u)-sol.fun*scale*h/2)
        violation=abs(u@Y*h) if null else 0.
        assert gap<2e-10 and violation<2e-10
        return sol.fun*scale*h/2,gap,violation
    free,fg,_=opt(False)
    null,ng,eq=opt(True)
    # Two clock conventions. Midpoint sampling enforces the two-valued clock
    # on the active interval. Cell averages allow any legal amplitude.
    def fill(t):
        return np.clip((np.arange(1,n+1)-t/h),0,1)
    avg=fill(b)-.5*fill(s)
    raw=(r>b).astype(float)-.5*(r>s).astype(float)
    uni=.5*fill(R)
    ref=math.sqrt(.75)
    b0=math.acos((1+math.cos(ref*T))/2)/ref
    baselines=dict(sample=fixed(raw),average=fixed(avg),unipolar=fixed(uni),
                   constant=fixed(np.full(n,.5)),reference=fixed(fill(b0)-.5),
                   frozen=fixed(fill(min(R,math.acos((1+math.cos(z*T))/2)/z))-.5))
    baselines['menu']=max(null,baselines['constant'],baselines['reference'],
                          baselines['unipolar'],baselines['frozen'])
    assert max(null,*baselines.values()) <= free+3e-10
    return dict(n=n,free=free,null=null,**baselines,dual_gap=max(fg,ng),null_violation=eq)

def main():
    path.mkdir(exist_ok=True)
    # Factorial design set independently of the solutions. All rates are
    # fractions of the radius-specific L_R. At rate 1.15 small radii need
    # not produce zero separation. Avoid the numerically ambiguous d(T) tie.
    params=[(.5,.605,.8),(.12,.94,.68),(.83,.95,.41)]
    rows=[]
    for j,(lam,mu,T) in enumerate(params):
        d=float(continuous(lam,mu,T,0,0)['threshold'])
        for frac in [.02,.10,.25,.5,.8,1.25,3.5]:
            for q in [0.,.35,.75,1.15]:
                rho=frac*d
                ct=continuous(lam,mu,T,rho,q)
                w,z=math.sqrt(lam),math.sqrt(mu)
                m=math.acos((1+math.cos(z*T))/2)/z
                Kx,Ky=(1-math.cos(w*T))/lam,(1-math.cos(z*T))/mu
                ceil=(Kx-2*(1-math.cos(w*m))/lam)/2
                bound=(Kx-Ky-2*ceil)/(Kx+Ky)
                for n in (256,1024):
                    row=dict(group=j,lam=lam,mu=mu,T=T,amp_frac=frac,q=q,rho=rho,
                             L=float(ct['L']),regime=ct['regime'],score=float(ct['score']),
                             ceil=ceil,crit_rho=bound,**test(ct,n))
                    rows.append(row)
        print('group',j,'finished',len(rows),'comparisons',flush=True)
    with (path/'challenge.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader(); w.writerows(rows)
    print('max reconstruction gap',max(r['dual_gap'] for r in rows),'max equality error',
          max(r['null_violation'] for r in rows))
    for n in (256,1024):
        fine=[r for r in rows if r['n']==n]
        print(n,Counter(r['regime'] for r in fine))
        good=[r for r in fine if r['score']>0]
        print('positive',len(good),'zero',len(fine)-len(good),
              'max relative grid deviation',max(abs(r['score']-r['free'])/r['score'] for r in good))
        for name in ('null','unipolar','constant','reference','frozen','menu','sample','average'):
            ratio=np.array([r[name]/r['free'] for r in good])
            print(name,'min,median,max, <.95, <.999, zero',min(ratio),np.median(ratio),max(ratio),
                  sum(ratio<.95),sum(ratio<.999),sum(ratio<1.e-8))
        for a in [.02,.10,.25,.5,.8,1.25,3.5]:
            sub=[r for r in good if r['amp_frac']==a]
            print('frac',a,len(sub),'median normalized by free',
                  *[round(np.median([r[name]/r['free'] for r in sub]),6)
                    for name in ('null','unipolar','constant','reference','frozen','menu','sample','average')])
if __name__=='__main__': main()
