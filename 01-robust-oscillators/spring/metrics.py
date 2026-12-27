from sweep import *
def load():
 a=pd.read_csv('data/shapes.csv',float_precision='round_trip').merge(pd.read_csv('data/two.csv',float_precision='round_trip'),on='id')
 g=pd.read_csv('data/physical.csv').merge(a,on='id')
 g['scale']=g.ms**2/g.m
 g['rr']=g.rho/g.dc
 g['ll']=g.ell/g.lr.replace(0,np.nan)
 return g
def counts(t,force,eta,stroke=5000):
 k=t.scale.values*force
 ok=(1+t.rho.values)*k/2<=stroke+1e-9
 cal={v:k*t[v].values for v in base+['best','paper','two']}
 p,b,m,w=map(cal.get,['paper','best','mono','two'])
 f=2*eta+1e-9
 passed=ok&(p>f)
 win=passed&(b<=f)
 substantial=win&(p>=1.2*f)&(p>=1.2*b)
 row=dict(eligible=ok.sum(),zero=(ok&(p<1e-9)).sum(),none=(ok&(p<=f)).sum(),
  single_pass=passed.sum(),both=(passed&(b>f)).sum(),win=win.sum(),solid=substantial.sum(),
  mono_win=(passed&(m<=f)).sum(),win_vs_two=(win&(w<=f)).sum(),solid_vs_two=(substantial&(w<=f)).sum(),
  two_rescue=(ok&(p<=f)&(w>f)).sum(),any20=(passed&(p>=1.2*b)).sum(),win_two_dominates=(win&(w>p)).sum())
 row.update({v:(ok&(x>f)).sum() for v,x in cal.items()})
 assert row['both']==row['best'] and row['best']+row['win']==row['paper']
 return row
def by(t,group):
 # precompute weighted counts: summing over every sensor limit by binary search
 scale=t.scale.values;rho=t.rho.values; p=t.paper.values;b=t.best.values;w=t.two.values;m=t.mono.values
 e=np.array(ERR)*2+1e-9
 out=np.zeros((len(t),9),dtype=np.int64)
 for f in F:
  ok=(1+rho)*scale*f/2<=5000+1e-9
  P,B,W,M=[np.searchsorted(e,x*scale*f) for x in [p,b,w,m]]
  A=np.searchsorted(e,p*scale*f/1.2)
  out+=np.array([np.full_like(P,len(e)),P,P-M,P-B,np.maximum(0,A-B),np.maximum(0,P-np.maximum(B,W)),np.maximum(0,A-np.maximum(B,W)),np.maximum(0,W-P),W]).T*ok[:,None]
 r=pd.DataFrame(out,columns='eligible pass mono_win win solid win_vs_two solid_vs_two two_rescue two'.split())
 r['group']=group
 return r.groupby('group',observed=True).sum()
def summarize():
 t=load()
 stats=pd.DataFrame([dict(F=f,eta=e,**counts(t,f,e)) for f,e in itertools.product(F,ERR)])
 stats.to_csv('data/counts.csv',index=False)
 print(stats.sum(),flush=True)
 print(stats.groupby('eta').sum().to_string(),flush=True)
 for key,q in [('relative_rate',pd.cut(t.ll.fillna(-.1),[-1,-.0001,0,.25,.35,.45,.5,.55,.6,.65,.7,.75,.8,.9,1,1e6])),
   ('rho_over_dc',pd.cut(t.rr,[-1,0,.25,.5,.6,.7,.8,.9,1,1.5,2,5,10,1000000])),('ratio',t.delta),('horizon',t.ms),('drift',t.rate),('gain',t.rho),('phase',pd.cut(t.p,[0,.1,.2,.3,.4,.5,.6,.7,.80001]))]:
  r=by(t,q);print(r.to_string(),flush=True)
  r.to_csv('data/by_'+key+'.csv')
  assert r.win.sum()==stats.win.sum()
 print('shape limit',len(t),'step vs mono vs paper vs strongest',
   [(c,(t[c]>1e-12).sum()) for c in ['step','mono','paper','best','two']])
 for s in [1900,3000,5000,10000,30000,np.inf]:
  print('stroke',s,sum(counts(t,f,1,s)['win'] for f in F),sum(counts(t,f,1,s)['eligible'] for f in F))
if __name__=='__main__':summarize()
