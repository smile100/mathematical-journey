"""Validate the reported CSV with Python 3.12 standard library. Run without -O."""
from pathlib import Path
from collections import Counter, defaultdict
import csv
import math

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
out = Path(__file__).resolve().parents[1] / "results"
with (out / "comparison.csv").open(newline="") as fp:
    rows = list(csv.DictReader(fp))
groups = defaultdict(list)
for r in rows:
    groups[r["case"]].append(r)
    s,b,c,e,T = (float(r[k]) for k in ("s","b","c","e","T"))
    assert all(x <= y + 1e-14 for x,y in zip([0,s,b,c,e],[s,b,c,e,T]))
    assert 0 < T <= 0.8 and 0 < float(r["lam"]) < float(r["mu"]) <= 1
    assert 0 <= float(r["rho"]) < 1 and float(r["L"]) >= 0
    if r["relative_rate"]:
        assert math.isclose(float(r["rate_scale"]) * float(r["relative_rate"]), float(r["L"]))
    assert abs(T-b-float(r["switch_elapsed"])) < 1e-14
    assert abs(T-s-float(r["stop_elapsed"])) < 1e-14
    energy = float(r["energy"])
    assert abs(energy-(T-s)/4) < 1e-14 and 0 <= energy <= 0.2
    v,grid,err = (float(r[k]) for k in ("score","grid_value","absolute_error"))
    assert v >= 0 and abs(abs(v-grid)-err) < 1e-15
    if v > 0:
        assert abs(float(r["relative_error"])-err/v) < 1e-12
    else:
        assert not r["relative_error"] and err <= 2e-12
    assert abs(float(r["quad_gap"])) < 1e-21 and abs(float(r["bal_residual"])) < 1e-21
    assert float(r["lp_backsub_gap"]) < 2e-12 and float(r["lp_constraint_violation"]) < 2e-11
assert len(groups)==27 and len(rows)==105
for key,group in groups.items():
    assert sorted(int(r['n']) for r in group)==([1024,2048,4096] if key.startswith('zoom') else [128,512,1024,2048])
    assert len({r["score"] for r in group}) == 1
last = {k:max(group,key=lambda r:int(r["n"])) for k,group in groups.items()}
pos = {k:float(r['relative_error']) for k,r in last.items() if float(r['score']) > 0}
assert len(pos)==24
assert max(pos.values()) < 0.00328
print("PASS",len(groups),"cases",len(rows),"LPs",len(pos),"positive cases")
print("Regimes",dict(Counter(r["regime"] for r in last.values())))
for prefix in ('main','zoom','test'):
    values = [v for k,v in pos.items() if k.startswith(prefix)]
    print(prefix,"finest grid, positive count",len(values),"max relative deviation",max(values))
assert max(v for k,v in pos.items() if k.startswith("main")) < 0.000606
zoom = [float(last["zoom%02d" % i]["score"]) for i in range(3)]
print('3-point continuous log-log slope', math.log(zoom[0]/zoom[2])/math.log(4))
a = last['main03']
print("main03", {k:a[k] for k in ("switch_elapsed","stop_elapsed","energy","score")})
print("Floating-point cross-checks only. The Lean proofs are independent.")
