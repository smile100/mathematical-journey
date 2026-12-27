from tworead import *
import scipy.optimize as so
def bench(rate):
 d=calc(pd.DataFrame(dict(p=.77,delta=.21,rho=.02,ell=np.array(rate)*.07)))
 for h in [.5,.60,.65,.7,.75]:d['mid'+str(int(100*h))]=two(d,h)['two']
 d['pair']=d[['mid50','mid60','mid65','mid70','mid75']].max(axis=1)
 for j in ['paper','step','best','mono','full','pair','mid50','mid60','mid65','mid70','mid75']: d[j+'_um']=9800*d[j]
 d['L']=rate
 return d
d=bench(np.arange(301)*.001)
d.to_csv('data/rate_curve.csv',index=False)
for key in ['best','paper','pair']:
 for e in [2.,2.4]:
  print(key,e,so.brentq(lambda q:bench([q])[key+'_um'][0]-e,.075,.26))
# switch and stopping times in a physical bench, sensitivity to unknown delay
row=bench([.15])
def lagbound(t):
 j=calc(row[stress[:7]].assign(zeta=0,N=0,mode=0,lag=t/70000),True)
 a=9800*min(row.meanA[0]-row.radA[0],j.meanA[0]-j.radA[0])
 b=9800*max(row.meanB[0]+row.radB[0],j.meanB[0]+j.radB[0])
 return a-b
print('delay us',so.brentq(lambda t:lagbound(t)-2,0,100))
q=(1-row.s[0])**.5
print('equal J',row.pair_um[0]*q)
print('minimum F',*[4/row[k+'_um'][0] for k in ['best','paper','pair']])
