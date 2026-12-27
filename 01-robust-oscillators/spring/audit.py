from tworead import *
from metrics import load
def audit():
 a=pd.read_csv('data/shapes.csv',float_precision='round_trip').merge(pd.read_csv('data/two.csv',float_precision='round_trip'),on='id')
 # All scaled problems, including those outside previously tested sensor thresholds
 for f in [.60,.65,.70,.75]:
  a['q'+str(f)]=two(a,f).two
 a['maxpair']=a[['two','q0.6','q0.65','q0.7','q0.75']].max(axis=1)
 a['ref']=a[['maxpair','best']].max(axis=1)
 a[['id','q0.6','q0.65','q0.7','q0.75','maxpair','ref']].to_csv('data/schedules.csv',index=False)
 u=a[a.paper>1e-10].copy()
 u['ratio']=u.paper/u.ref
 print('extra over all',len(u),len(u.query('ratio>1.20')),len(u.query('ratio>1.01')))
 print(u.nlargest(6,'ratio').to_string(index=False))
 # Targeted dense switch checks for comparator; no stop.
 v=a.query('paper-best>1e-8').sample(180,random_state=470)
 v=pd.concat([v,a.sample(60,random_state=900)])
 v=v[['p','delta','rho','ell','s','b','bfull','id','full']].rename(columns={'full':'target'})
 v=v.merge(pd.DataFrame({'cur':np.linspace(0,1,1001)}),how='cross')
 v['bfull']=v.cur
 v=v.assign(zeta=0,N=0,mode=0,lag=0)
 t=calc(v,True)
 dif=t.full-t.target
 print('full score discrepancy',dif.max(), 'exception',(dif>1e-10).sum())
 z=t.groupby('id').agg(optimized=('target','first'),dense=('full','max'))
 z.to_csv('validation/full.csv')
 # Screening over complete grid with five schedules
 m=pd.read_csv('data/physical.csv').merge(a[['id','rho','maxpair','best','paper']],on='id')
 count=[]
 for f in F:
  scale=m.ms**2*f/m.m
  ok=(1+m.rho)*scale<=1e4+1e-9
  for err in ERR:
   threshold=2*err+1e-9
   p=m.paper*scale>threshold;z=m.maxpair*scale>threshold;b=m.best*scale>threshold
   count.append(dict(F=f,eta=err,n=ok.sum(),step2=(ok&z).sum(),step2_only=(ok&z&~p).sum(),paper_only=(ok&~z&p).sum(),win=(ok&~z&p&~b).sum(),solid=(ok&~z&~b&(m.paper*scale>=1.2*threshold)).sum()))
 tab=pd.DataFrame(count)
 tab.to_csv('data/counts_two.csv',index=False)
 print(tab.sum())
if __name__=='__main__':audit()
if __name__=='__main__':
 t=load()
 r=t.query('k==100 and delta==.21 and m==1 and ms==70').merge(pd.read_csv('data/schedules.csv'),on='id')
 r['case']=np.select([r.mono*9800>2,r.best*9800>2,(r.paper*9800>2)&(r.maxpair*9800<=2),r.paper*9800>2,r.maxpair*9800>2],['M','B','P','T','D'],'-')
 r.to_csv('data/bench_map.csv',index=False)
