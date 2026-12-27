#!/usr/bin/env python3
"""Independent LP cross-check of the spring terminal model, using SciPy/HiGHS.

Use: python validation/check.py
Reads validation/cases.csv beside this script. Required columns:
id,p,delta,rho,ell,s,b. Fractions s,b use REMAINING time, not elapsed time.
Outputs validation/results.csv for N=256 and N=1024 by default.

All outputs are dimensionless: multiply displacements by Fmax*T**2/m.
This check uses midpoint collocation, NOT exact continuous-time integrals.
The input on each cell is the mean of the continuous contact command.
No LP invokes the contact solver or uses its candidate switch times in
computing the optimum. The fixed-input LP and grid-optimum LP are distinct.
"""
from pathlib import Path
import csv
import argparse
import math
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent


def lp(c, A, rhs, bounds):
    sol = linprog(c, A_ub=A, b_ub=rhs, bounds=bounds,
                  method="highs-ds", options={
                      "primal_feasibility_tolerance": 1e-10,
                      "dual_feasibility_tolerance": 1e-10,
                  })
    if not sol.success:
        raise ArithmeticError(sol.message)
    return sol


def check(p, delta, rho, ell, s, b, n):
    assert p > 0 and delta > 0 and 0 <= rho < 1 and ell >= 0
    assert -1e-12 <= s <= b+1e-12 and b <= 1+1e-12
    # Fraction of cell i to the right of t is clip(i+1-nt,0,1).
    i = np.arange(n, dtype=float)
    r = (i+0.5)/n
    q = 2*np.clip(i+1-n*b, 0, 1)-np.clip(i+1-n*s, 0, 1)
    X = r * np.sinc((p/math.sqrt(1+delta))*r/np.pi)
    Y = r * np.sinc(p*r/np.pi)
    # Center gains at unity and scale the LP to reduce cancellation.
    scale = max(rho, np.max(np.abs(X-Y)), 1e-14)
    diff = (X-Y)/scale
    rad = rho/scale
    D = sp.diags([-1., 1.], [0, 1], shape=(n-1,n), format="csr")
    A = sp.block_diag([sp.vstack([D, -D])]*2, format="csr")
    rhs = np.full(A.shape[0], ell/(scale*n))
    G = sp.hstack([sp.diags(X), -sp.diags(Y)], format="csr")
    E = sp.eye(n,format="csr")
    # min mean h_i, h_i >= +/-[diff_i + X_i a_i - Y_i b_i].
    # a,b are deviations of gains from unity divided by scale.
    mat = sp.bmat([[A, None], [G, -E], [-G, -E]], format="csr")
    bounds = [(-rad,rad)]*(2*n)
    opt = lp(np.r_[np.zeros(2*n), np.ones(n)], mat,
             np.r_[rhs, -diff, diff], bounds+[(0,None)]*n)
    v = max(0., opt.fun*scale/n)
    # For prescribed q the possible signed output is a symmetric interval
    # around the nominal output. One support LP determines its half-width.
    support = lp(np.r_[q*X, -q*Y], A, rhs, bounds)
    center = float(q @ (X-Y))/n
    width = max(0., -support.fun*scale/n)
    fixed = max(0., abs(center)-width)
    # A positive excess indicates solver roundoff, not a superior design.
    if fixed > v + max(5e-12, 1e-8*v):
        raise ArithmeticError(f"fixed={fixed:g} exceeds grid optimum {v:g}")
    return dict(N=n,lp_opt=v,lp_fixed=fixed,
                fixed_over_opt=(fixed/v if v>1e-14 else ""),
                fixed_nominal=center,fixed_radius=width,
                fixed_grid_energy=float(q @ q/n))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path, default=ROOT/"cases.csv")
    ap.add_argument("--output", type=Path, default=ROOT/"results.csv")
    ap.add_argument("--N", nargs="+", type=int, default=[256,1024])
    args = ap.parse_args()
    fields = ["p","delta","rho","ell","s","b"]
    with args.input.open(encoding="utf-8-sig",newline="") as rf:
        data = list(csv.DictReader(rf))
    if not data:
        raise ValueError("No input rows")
    with args.output.open("w",encoding="utf-8",newline="") as wf:
        writer = None
        for row in data:
            values = {key: float(row[key]) for key in fields}
            for n in args.N:
                result = dict(id=row["id"], **values, **check(**values,n=n))
                if writer is None:
                    writer = csv.DictWriter(wf,fieldnames=result.keys())
                    writer.writeheader()
                writer.writerow(result)
            wf.flush()
    print(f"{len(data)} cases x {len(args.N)} resolutions -> {args.output}")


if __name__=="__main__":
    main()
