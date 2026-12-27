"""Seeded sensitivity check chosen after the factorial study. Not population evidence."""
from challenge import test, path
from compare import continuous
from concurrent.futures import ProcessPoolExecutor
import numpy as np, csv
def evaluate(p):
    lam,mu,T,frac,q=p
    d=float(continuous(lam,mu,T,0,0)['threshold'])
    rho=frac*d
    ct=continuous(lam,mu,T,rho,q)
    return dict(lam=lam,mu=mu,T=T,amp_frac=frac,q=q,rho=rho,L=float(ct['L']),
                regime=ct['regime'],score=float(ct['score']),**test(ct,512))
def main():
    rng=np.random.default_rng(20261225)
    pts=[]
    for _ in range(96):
        mu=rng.uniform(.25,1)
        pts.append((mu*rng.uniform(.1,.92),mu,rng.uniform(.32,.8),
                    np.exp(rng.uniform(np.log(.02),np.log(3.5))),rng.uniform(.01,1.15)))
    with ProcessPoolExecutor(max_workers=3) as pool:
        rows=list(pool.map(evaluate,pts))
    with (path/'randomized.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    pos=[r for r in rows if r['score']>0]
    print('seed 20261225, 96 cases, positive',len(pos))
    print('max absolute / relative free deviation',
           max(abs(r['free']-r['score']) for r in pos),max(abs(r['free']/r['score']-1) for r in pos))
    for name in ('menu','average','sample','null'):
        ratio=np.array([r[name]/r['free'] for r in pos])
        print(name,'minimum median max <.95',min(ratio),np.median(ratio),max(ratio),sum(ratio<.95))
    x=np.array([r["average"]/r["menu"] for r in pos if r["menu"]>1e-14])
    print('avg/menu count min median max',len(x),min(x),np.median(x),max(x))
if __name__=='__main__':main()
