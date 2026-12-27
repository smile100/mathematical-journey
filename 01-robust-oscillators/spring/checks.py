from tworead import *
a=pd.read_csv('data/shapes.csv',float_precision='round_trip')
g=pd.read_csv('data/physical.csv').merge(a,on='id')
p=np.sqrt(60.5)*.08
case=calc(pd.DataFrame([[p,.21,.02,0]],columns=S))
case=calc(pd.DataFrame([[p,.21,.02,.75*case.lc[0]]],columns=S))
case['id']=-1
custom=g.query('m==1 and k==100 and ms==70 and delta==0.21 and rho==0.02').copy()
sample=pd.concat([case,custom[a.columns],a.query('paper>1e-7 and paper-best>1e-6').sample(18,random_state=2026),a.query('paper>1e-7 and paper-best<=1e-6').sample(16,random_state=2026),a.query('paper<=1e-14').sample(9,random_state=2026)],ignore_index=True).drop_duplicates('id').reset_index(drop=True)
sample=pd.concat([sample,two(sample)],axis=1)
sample.to_csv('validation/cases.csv',index=False)
print('generated',len(sample))
