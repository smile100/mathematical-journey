from metrics import *
from tworead import two
# Both known damping and a pure, fixed delay are tests of a frozen pulse.
# 'rebal' restores nominal Y signed mass relative to its active unsigned mass.
def area(w,d,r):
 v=np.sqrt(w*w-d*d)
 return (1-np.exp(-d*r)*(np.cos(v*r)+d*np.sin(v*r)/v))/(w*w)
def rebal(g,zeta):
 p=g.p.to_numpy();d=zeta*p/np.sqrt(1+g.delta.to_numpy())
 s=g.s.to_numpy(); b=g.b.to_numpy()
 r=(area(p,0,b)-area(p,0,s))/(area(p,0,1)-area(p,0,s))
 target=area(p,d,s)+r*(area(p,d,1)-area(p,d,s))
 l=s.copy();h=np.ones_like(l)
 for j in range(42):
  t=(l+h)/2
  small=area(p,d,t)<target
  l=np.where(small,t,l);h=np.where(small,h,t)
 return (l+h)/2
def run(g):
 out=[]
 for f in F:
  k=g.scale*f
  for e in ERR:
   t=2*e+1e-9
   win=g.loc[((1+g.rho)*k<=10000+1e-9)&(k*g.paper>t)&(k*g.best<=t)].copy()
   if len(win):
    win['F']=f; win['eta']=e; out.append(win)
 win=pd.concat(out,ignore_index=True)
 win['u']=win.F*win.scale
 win['v']=win.paper*win.u
 win['strong']=win.v>=1.2*(2*win.eta+1e-9)
 win['bothwin']=win.two*win.u<=2*win.eta+1e-9
 win['e_low']=win.best*win.u/2;win['e_high']=win.v/2
 win['t_reverse']=win.ms*(1-win.b);win['t_stop']=win.ms*(1-win.s)
 win['two_um']=win.two*win.u
 print('vs two, big advantage')
 fields='m k ms delta rho rate F eta e_low e_high two_um t_reverse t_stop'.split()
 print(win[win.strong&win.bothwin][fields].round(6).to_string(index=False))
 # Cross-check nontrivial advantage against a different step sampling schedule.
 for j in [.6,.65,.7,.75]:
  win['two_'+str(int(j*100))]=two(win,h=j).two*win.u
 mx=win[['two_um','two_60','two_65','two_70','two_75']].max(axis=1)
 print('best of 5 schedules also fails',sum(mx<=2*win.eta+1e-9),'with 20 percent',sum((mx<=2*win.eta+1e-9)&win.strong))
 win['beats5']=mx<=2*win.eta+1e-9
 win.to_csv('data/wins.csv',index=False)
 print('different ids',win.id.nunique(), 'rate range',win.ll.min(),win.ll.max(),win.loc[win.strong,'ll'].min(),win.loc[win.strong,'ll'].max())
 print('>dT',sum(win.rr>=1),'0.55-0.8',sum(win.ll.between(.55,.8)))
 # Freeze the ideal solution. Compare retention of its own guarantee.
 def bench(frame):
  rows=[];vals={}
  for tag,zeta,hz,mode,lag,adjust in specs:
   x=frame['p delta rho ell s b bfull'.split()].copy()
   x['zeta']=zeta;x['N']=(frame.ms*hz/1000).round();x['mode']=mode;x['lag']=lag*.001/frame.ms
   if adjust:x['b']=rebal(frame,zeta)
   y=calc(x,True)
   v=y.paper*frame.u
   t=2*frame.eta+1e-9
   vals[tag]=v
   ideal=frame.paper*frame.u
   rows.append(dict(test=tag,zeta=zeta,hz=hz,mode=mode,delay_us=lag,retimed=adjust,retain=(v>t).sum(),
    retain_strong=(v>=1.2*t).sum(),median_ratio=np.median(v/ideal),zero=(v<=1e-9).sum(),n=len(v)))
  return pd.DataFrame(rows),pd.DataFrame(vals)
 specs=[('continuous',0,0,0,0,0)]
 for hz in [1000,2000,5000,10000,20000,50000]:
  for mode in (1,2):
   specs.append((('round' if mode==1 else 'avg')+str(hz),0,hz,mode,0,0))
 for z in [.002,.005,.01,.02,.05,.1,.2]:
  for adjust in [0,1]:
   specs.append((('retime' if adjust else 'damping')+str(z),z,0,0,0,adjust))
 for lag in [10,20,50,100,200,500,1000,2000]:
  specs.append(('lag'+str(lag),0,0,0,lag,0))
 for z in [.01,.05]:
  for lag in [0,100,500]:
   for a in [0,1]:
    specs.append(('mix'+str(z)+'_'+str(lag)+'_'+str(a),z,5000,2,lag,a))
 q,vals=bench(win)
 print(q.to_string(index=False))
 q.to_csv('data/stress.csv',index=False)
 vals[['round1000','avg1000','damping0.01','retime0.01','lag100','mix0.01_100_0','mix0.01_100_1']].to_csv('data/stress_values.csv',index_label='win_row')
 j=win.query('m==1 and k==100 and ms==70 and delta==0.21 and rho==0.02 and F==2 and rate==0.15 and eta==1').index
 q['example_um']=vals.loc[j[0]].to_numpy()
 q.to_csv('data/stress.csv',index=False)
 print(q[['test','example_um']].round(4).to_string(index=False))
 print('example detailed',win.loc[j].T.to_string())
 case=pd.read_csv('validation/cases.csv').iloc[:1].assign(ms=80,u=6400,eta=.1)
 _,vals=bench(case)
 vals.T.to_csv('data/paper_example_sensitivity.csv')
if __name__=='__main__':run(load())
