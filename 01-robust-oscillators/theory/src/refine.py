"""Post hoc mesh refinement at the worst cell-average realization in the random study."""
from challenge import test, path
from compare import continuous
import csv
with (path/'randomized.csv').open() as f:
    records=list(csv.DictReader(f))
i,r=min(((i,r) for i,r in enumerate(records) if float(r['score'])>0),
        key=lambda p:float(p[1]['average'])/float(p[1]['free']))
ct=continuous(*[float(r[k]) for k in ('lam','mu','T','rho','q')])
print("worst random case, zero-based",i)
print({k:r[k] for k in ('lam','mu','T','rho','amp_frac','q','L','score','regime')})
with (path/'refine.csv').open('w',newline='') as f:
    for n in (256,512,1024,2048,4096):
        result=test(ct,n)
        if n==256:
            writer=csv.DictWriter(f,fieldnames=list(result));writer.writeheader()
        writer.writerow(result)
        print(n,*(result[name]/result['free'] for name in ['average','sample','menu']),
              'free/continuous',result['free']/float(ct['score']),flush=True)
