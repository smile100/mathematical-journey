import numpy as np,pandas as pd,ctypes as ct
import itertools,subprocess,pathlib,os
root=pathlib.Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault('OMP_NUM_THREADS','6')
(root/'data').mkdir(exist_ok=True)
if not (root/'model.so').exists() or (root/'model.cpp').stat().st_mtime>(root/'model.so').stat().st_mtime:
 subprocess.run(['g++','-O3','-fopenmp','-fPIC','-shared','model.cpp','-o','model.so'],check=True)
lib=ct.CDLL(str(root/'model.so'))
S='p delta rho ell'.split()
cols='dc lc R lr median s b paper step mono balance frozen bfull full meanA radA meanB radB'.split()
base='step mono balance frozen full'.split()
stress='p delta rho ell s b bfull zeta N mode lag'.split()
def calc(d,x=False):
 a=np.ascontiguousarray(d[stress if x else S].to_numpy(float))
 names= ('paper step mono balance frozen full Rd meanA radA meanB radB'.split() if x else cols)
 y=np.zeros((len(a),len(names)))
 f=lib.test if x else lib.compute
 f.restype=None
 f(len(a),ct.c_void_p(a.ctypes.data),ct.c_void_p(y.ctypes.data))
 t=pd.DataFrame(y,columns=names,index=d.index)
 t['best']=t[base].max(axis=1)
 return pd.concat([d,t],axis=1)
M=[.25,.5,1,2]
K=[25,50,100,175,250,450,800,1000]
D=[.01,.02,.05,.10,.15,.21,.30,.50]
T=[5,10,15,20,25,30,40,50,60,70,80,100,120,160,200]
R=[0,.0005,.001,.002,.003,.005,.008,.01,.015,.02,.03,.05]
L=[0,.002,.005,.01,.02,.04,.05,.075,.1,.125,.15,.2,.3,.5,1,2]
F=[.1,.25,.5,1.,2.,4.,6.,8.]
ERR=[.01,.05,.1,.2,.5,1,2,3.125,5,10,20,50]
def grid():
 t=pd.DataFrame(itertools.product(M,K,D,T),columns=['m','k','delta','ms'])
 t['p']=t.ms*1e-3*np.sqrt(t.k*(1+t.delta)/t.m)
 t=t[t.p<=.8+1e-13].reset_index(drop=True)
 t['p']=t.p.round(13)
 t=t.merge(pd.DataFrame(itertools.product(R,L),columns=['rho','rate']),how='cross')
 t['ell']=(t.ms*.001*t.rate).round(14)
 return t
def main():
 g=grid()
 a=g[S].drop_duplicates(ignore_index=True)
 a.insert(0,'id',np.arange(len(a)))
 print('physical cases',len(g),'normalized',len(a),flush=True)
 a=calc(a)
 print('max loss vs best',(a.best-a.paper).max(),flush=True)
 print(a.iloc[(a.best-a.paper).argmax()],flush=True)
 assert (a.paper>=a.best-3e-12).all()
 assert (a.s>=0).all() and (a.s<=a.b+1e-10).all() and (a.b<=1).all()
 g=g.merge(a[['id']+S],on=S,validate='many_to_one')
 g=g[['id','m','k','ms','rate']]
 a.to_csv('data/shapes.csv',index=False)
 g.to_csv('data/physical.csv',index=False)
 print('done',flush=True)
def demo():
 p=np.sqrt(60.5)*.08
 d=calc(pd.DataFrame([[p,.21,.02,0]],columns=S))
 d=calc(pd.DataFrame([[p,.21,.02,.75*d.lc[0]]],columns=S))
 print(d.T)
 print('um',d.paper*6400, 'elapsed ms',80*(1-d.b),80*(1-d.s))
 return d
if __name__=='__main__':
 demo()
 main()
