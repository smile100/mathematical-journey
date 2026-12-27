"""Post hoc clock rule, tried on 5 meshes and a fresh near-critical panel.
Uses neither a free LP nor its dual variables to construct the command.
"""
import numpy as np, csv
from concurrent.futures import ProcessPoolExecutor
from challenge import test, path, lp, block_diag, diags, vstack
from compare import continuous

def corrected(ct,n):
    T,rho,L,s=map(float,[ct['T'],ct['rho'],ct['L'],ct['s']])
    assert float(ct['e'])==T and 0<s<T
    w,z=np.sqrt([float(ct['lam']),float(ct['mu'])])
    step=T/n
    r=(np.arange(n)+.5)*step
    X,Y=np.sin(w*r)/w,np.sin(z*r)/z
    # Active fractions t_i, from early to late physical time by descending i.
    t=np.clip(np.arange(1,n+1)-s/step,0,1)
    weights=t*Y
    half=weights.sum()/2
    positive=np.clip((half-(np.cumsum(weights[::-1])[::-1]-weights))/Y,0,t)
    u=positive-.5*t
    res=abs(Y@u)*step
    assert res<1e-13 and max(abs(u))<=.500000000001
    # Independent minimization. Eliminate unused prefix: any active segment
    # can be extended by its endpoint value, without violating the rate cap.
    sel=t>0
    u,X,Y=u[sel],X[sel],Y[sel]
    k=len(u)
    scale=.001
    C=np.r_[X*u,-Y*u]
    d=diags([-np.ones(k-1),np.ones(k-1)],[0,1],shape=(k-1,k))
    D=vstack([d,-d],format='csr')
    A=block_diag([D,D],format='csr')
    def worst(sign):
        q=sign*C
        opt=lp(q,A,np.full(4*(k-1),step*L/scale),[(0,2*rho/scale)]*(2*k))
        return step*(scale*opt.fun+(1-rho)*q.sum())
    return max(0.,worst(1),worst(-1)),res

def evaluate(p):
    lam,mu,T,rho,q,n,study=p
    ct=continuous(lam,mu,T,rho,q)
    cor,err=corrected(ct,n)
    other=test(ct,n)
    assert cor<=other["free"]+1e-12
    return dict(study=study,lam=lam,mu=mu,T=T,rho=rho,q=q,score=float(ct['score']),
                corrected=cor,balance_error=err,**other)

def main():
    with (path/'randomized.csv').open() as f:
        rows=list(csv.DictReader(f))
    bad=min((r for r in rows if float(r['score'])>0),key=lambda r:float(r['average'])/float(r['free']))
    pts=[(*[float(bad[k]) for k in ('lam','mu','T','rho','q')],n,'selected')
         for n in (256,512,1024,2048,4096)]
    rng=np.random.default_rng(20261226)
    for _ in range(48):
        mu=rng.uniform(.25,1)
        lam=mu*rng.uniform(.1,.92)
        T=rng.uniform(.32,.8)
        d=float(continuous(lam,mu,T,0,0)['threshold'])
        rho=d*rng.uniform(1.1,3.5)
        q=rng.uniform(.95,.99)
        pts.append((lam,mu,T,rho,q,512,'extra'))
    with ProcessPoolExecutor(max_workers=3) as pool:
        data=list(pool.map(evaluate,pts))
    with (path/'clock.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(data[0]));writer.writeheader();writer.writerows(data)
    for r in data[:5]:
        print(r['n'],'selected corrected/free',r['corrected']/r['free'])
    print('new panel 48 at N=512')
    for key in ('sample','average','corrected','menu','null'):
        y=np.array([r[key]/r['free'] for r in data[5:]])
        print(key,'min median max zeros <.95',min(y),np.median(y),max(y),sum(y==0),sum(y<.95))
    print('worst equality error',max(r['balance_error'] for r in data))
    print('improved over average',sum(r['corrected']>r['average'] for r in data[5:]))
    print('minimum free value',min(r['free'] for r in data[5:]))
if __name__=='__main__':main()
