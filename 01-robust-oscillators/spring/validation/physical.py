"""Cross-check selected physical examples directly with midpoint LPs; SI-scale results in microns."""
from trace import gap
from check import lp
from pathlib import Path
import pandas as pd
import numpy as np
import scipy.sparse as sp
from math import sqrt
root=Path(__file__).resolve().parent
cases=pd.read_csv(root.parent/'data'/'wins.csv',float_precision='round_trip')
cases=cases[(cases.F==2)&(cases.eta==1)&(cases.id.isin([11482,151050]))]
assert len(cases)==2
rows=[]
for x in cases.itertuples():
 for N in [320,1280]:
  for h in [.5,.6,.65,.7,.75]:
   j=gap(x.p,x.delta,x.rho,x.ell,N,round(1/(1-h))) if h==.5 else None
   # direct LP with two arbitrary observations, independently of the score weights
   r=np.arange(N);t=np.maximum(0,np.array([h,1])[:,None]-(r+.5)/N)
   X=t*np.sinc(x.p*t/(np.pi*sqrt(1+x.delta)))/N;Y=t*np.sinc(x.p*t/np.pi)/N
   D=sp.diags([-1.,1.],[0,1],shape=(N-1,N));H=sp.block_diag([sp.vstack([D,-D])]*2)
   g=sp.csr_matrix(np.hstack([X,-Y]));col=sp.csr_matrix(-np.ones((2,1)))
   A=sp.bmat([[H,None],[g,col],[-g,col]],format='csr')
   v=(X-Y).sum(axis=1)
   sol=lp(np.r_[np.zeros(2*N),1],A,np.r_[np.full(H.shape[0],x.ell/N),-v,v],[(-x.rho,x.rho)]*(2*N)+[(0,None)])
   ref=x.two_um if h==.5 else getattr(x,'two_'+str(round(h*100)))
   rows.append([x.id,N,str(h),sol.fun*x.u,ref])
  for k in (8,32):
   rows.append([x.id,N,str(k)+'_readouts',gap(x.p,x.delta,x.rho,x.ell,N,k)*x.u,None])
t=pd.DataFrame(rows,columns=['id','N','schedule','lp_um','analytic_um'])
print(t)
assert (t[t.N==1280].lp_um-t[t.N==1280].analytic_um).abs().max()<1e-4
t.to_csv(root/'physical_checks.csv',index=False)
