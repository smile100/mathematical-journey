from metrics import *
from tworead import two
def run():
 w=pd.read_csv('data/wins.csv',float_precision='round_trip')
 m=w['u']
 th=2*w.eta+1e-9
 vals=w[['two_um','two_60','two_65','two_70','two_75']].max(axis=1)
 d=[]
 for col in ['two_um','two_60','two_65','two_70','two_75','max']:
  x=vals if col=='max' else w[col]
  for eq in [False,True]:
   a=x*np.sqrt(1-w.s) if eq else x
   d.append(dict(type=col,equal_command_energy=eq,win=(a<=th).sum(),win20=((a<=th)&w.strong).sum(),n=len(w)))
 print(pd.DataFrame(d))
 pd.DataFrame(d).to_csv('data/two_energy.csv',index=False)
 print('custom and paper cases')
 ca=pd.read_csv('validation/cases.csv').iloc[:17].copy()
 ca['scale']=[6400]+[9800]*16
 ca['rate']=ca.ell/np.where(ca.id==-1,.080,.070)
 for f in [.5,.60,.65,.7,.75]:
  t=two(ca,f)
  ca['step'+str(int(f*100))]=t.two*ca.scale;ca['coef'+str(int(f*100))]=t['lambda']
 ca['bestpair']=ca[['step50','step60','step65','step70','step75']].max(axis=1)
 print(ca[['id','rate','step50','step70','bestpair']].round(6))
 ca.to_csv('data/example.csv',index=False)
 # Uncertain fixed latency or damping. Exact for the specified finite sets,
 # giving upper bounds on the guaranteed margin over a continuous range.
 def band(tag,z,lag,reference):
  x=w['p delta rho ell s b bfull'.split()].copy()
  x['zeta']=z;x['N']=0;x['mode']=0;x['lag']=lag*.001/w.ms
  y=calc(x,True)
  low=(y.meanA-y.radA)*m
  high=(y.meanB+y.radB)*m
  if reference is None:return low,high
  # Also use opposing endpoints: if orientation were to reverse, there is
  # no uniformly positive inverted orientation because reference is positive.
  gap=(np.minimum(low,reference[0])-np.maximum(high,reference[1])).clip(lower=0.)
  select=w.query('m==1 and k==100 and delta==.21 and ms==70 and rho==.02 and rate==.15 and F==2 and eta==1').index[0]
  return dict(test=tag,zeta=z,delay_us=lag,known_pass=(y.paper*m>th).sum(),unknown_pass=(gap>th).sum(),
   possible_overlap=(gap<=1e-9).sum(),example_um=gap.loc[select],known_um=y.paper.loc[select]*m.loc[select])
 ref=band('ideal',0,0,None)
 rows=[]
 for d in [1,2,5,10,20,50,100,200,500,1000]:
  rows.append(band('lag',0,d,ref))
 for z in [.0001,.0005,.001,.002,.005,.01,.02,.05,.10]:
  rows.append(band('zeta',z,0,ref))
 # Nominal zeta 5% vs 4.9%, 4.5%, etc.
 for z in [.0499,.049,.045,.04]:
  rows.append(band('zeta_5',z,0,band('d',.05,0,None)))
 a=pd.DataFrame(rows)
 print(a.to_string(index=False))
 a.to_csv('data/uncertainty.csv',index=False)
if __name__=='__main__':run()
