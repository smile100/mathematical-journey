"""Check final archive data and proof log. Python standard library, no solver."""
import csv, statistics, re, math
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parents[1]
out=root/'results'
def read(name,n):
    with (out/(name+'.csv')).open() as f:
        data=[{k:(v if k in ['study','regime'] else float(v)) for k,v in r.items()} for r in csv.DictReader(f)]
    assert len(data)==n
    return data
fact=read('challenge',168)
rnd=read('randomized',96)
ref=read('refine',5)
clk=read('clock',53)
hold=read('hold',53)
for r in fact+rnd+clk+ref:
    assert max(r['null'],r['constant'],r['unipolar'],r['frozen'],r['reference'])==r['menu']
    assert 0<=r['menu']<=r['free']+3.e-10
    assert r['dual_gap']<2.e-10 and r['null_violation']<2.e-10
    if 'score' in r and r['score']==0: assert abs(r['free'])<2.e-11
def ratios(data,key): return [r[key]/r['free'] for r in data]
def positive(data): return [r for r in data if r['score']>0]
def close(x,y): assert abs(x-y)<0.000002,(x,y)
def count(a):return sum(x<.95 for x in a)
fine=positive([r for r in fact if r['n']==1024])
coarse=positive([r for r in fact if r['n']==256])
assert len(fine)==len(coarse)==78 and len(positive(rnd))==89
assert len({(r['group'],r['amp_frac'],r['q'],r['n']) for r in fact})==168
keys=['constant','reference','null','unipolar','frozen','menu','sample','average']
assert [count(ratios(fine,k)) for k in keys]==[54,58,51,36,27,6,2,0]
for k in keys:
    a=ratios(fine,k)
    print(k,'minimum, median, count below 95 percent',min(a),statistics.median(a),count(a))
close(min(ratios(fine,'menu')),.756586)
close(max(r["average"]/r["menu"] for r in fine),1.321726)
close(min(ratios(fine,'average')),.999972)
assert sum(r["sample"]==0 for r in coarse)==1
assert count(ratios(positive(rnd),'menu'))==2
assert sum(r["sample"]==0 for r in positive(rnd))==4 and count(ratios(positive(rnd),"sample"))==7
assert [i for i,r in enumerate(rnd) if r['score']>0 and r['average']<.95*r['free']]==[72]
for a,b in zip(ref,clk[:5]):
    for k in ('free','average','sample','menu'):
        assert math.isclose(a[k],b[k],abs_tol=1e-18)
for a,b in zip(hold,clk):
    assert a['score']==b['score'] and a['n']==b['n'] and a['study']==b['study']
    for k in ('average','sample','corrected'):
        assert 0<=a[k+'_ratio']<=1.00001 and math.isclose(a[k]/a['score'],a[k+'_ratio'])
assert all(r["sample"]==0 for r in hold[5:]+clk[5:])
assert sum(r["sample_constant_slack"]>=0 for r in hold[5:])==36
assert all(r['average']<r['corrected'] for r in clk[5:])
close(min(ratios(clk[5:],'corrected')),.990310)
close(min(r['corrected_ratio'] for r in hold[5:]),.97329)
for data in (clk[5:],hold[5:]):
    for k in ('average','corrected'):
        a=ratios(data,k) if 'free' in data[0] else [r[k+'_ratio'] for r in data]
        print('grid' if 'free' in data[0] else 'held',k,'min median max',min(a),statistics.median(a),max(a))
log=(out/'lean.log').read_text()
names=re.findall(r"^Checking (\w+)",log,re.M)
assert len(names)==len(set(names))==52
assert set(names)=={f.stem for f in (root/'lean').glob('*.lean')}
assert log.count("depends on axioms:")==log.count("[propext, Classical.choice, Quot.sound]")==184
assert all(s not in log for s in ['sorryAx','error:','warning:'])
for k in ('Energy.minimum','Optimal.scalar','Optimal.stop_only','NullBound.interval','ReadoutPulse.best_sensor','Hold.extremes'):
    assert "'"+k+"' depends on axioms:" in log
print('PASS. 52 Lean modules and 184 reports. 84 factorial, 96 random and 48 targeted cases. Folded results verified.')
