"""DriveLab 06. Continuous certificate and independent discretized minimax LP.

Run with Python 3.12, numpy, scipy and mpmath, from any directory.
Outputs are floating diagnostics, not interval enclosures. The root finder
selects a sign crossing, it does not assume the crossing is unique.
Each rho > 0 experiment uses L = fraction * C_R * d'(R), where R <= T.
For rho = 0 only, the parameter in the fraction slot denotes absolute L.
"""
from pathlib import Path
import csv
import math
import platform

import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import block_diag, diags, eye, hstack, vstack
import mpmath as mp

OUT = Path(__file__).resolve().parents[1] / 'results'
mp.mp.dps = 55
sin, cos, acos = mp.sin, mp.cos, mp.acos
ZERO, ONE = mp.mpf(0), mp.mpf(1)
TOL = mp.mpf('1e-21')
STEPS = 92


def bisect(fn, lo, hi):
    """Maintain opposite endpoint signs; no monotonicity assumption."""
    a, b = fn(lo), fn(hi)
    if not a:
        return lo
    if not b:
        return hi
    assert a < 0 < b, (a, b, lo, hi)
    for _ in range(STEPS):
        t = (lo + hi) / 2
        if fn(t) < 0:
            lo = t
        else:
            hi = t
    return (lo + hi) / 2


def continuous(lam, mu, T, rho, fraction):
    """Independent high-precision evaluation of the theorem's scalar system."""
    lam, mu, T, rho, fraction = map(lambda x: mp.mpf(str(x)), (lam, mu, T, rho, fraction))
    w, z = mp.sqrt(lam), mp.sqrt(mu)
    assert 0 < w < z <= 1 and 0 < T <= mp.mpf('.8') and 0 <= rho < 1
    a, cap = 1 - rho, 1 + rho

    def X(r):
        return sin(w * r) / w

    def Y(r):
        return sin(z * r) / z

    def d(r):
        return (X(r) - Y(r)) / (X(r) + Y(r)) if r else ZERO

    def slope(r):
        if not r:
            return ZERO
        return 2 * (cos(w*r)*Y(r) - cos(z*r)*X(r)) / (X(r)+Y(r))**2

    R = T if rho >= d(T) else bisect(lambda r: d(r) - rho, ZERO, T)
    CR = a / (1 - d(R))
    cut = CR * slope(R)
    L = cut * fraction if rho else fraction
    assert L >= 0

    def point(b, x):
        z0 = cos(z*b)
        s = acos(min(ONE, z0+x)) / z
        e = acos(z0-x) / z
        c = acos(min(ONE, 2*cos(w*b) - cos(w*s))) / w
        C = (a + L*(c-b)) / (1 - d(b))
        top = C*(1+d(b)) + L*(e-b)
        return s, b, c, e, C, top

    def width(b):
        return min(1-cos(z*b), cos(z*b) - cos(z*T))

    def capped(b):
        edge = width(b)
        full = point(b, edge)
        if full[-1] <= cap:
            return full
        x = bisect(lambda x: point(b, x)[-1] - cap, ZERO, edge)
        return point(b, x)

    def secant(data):
        s, b, _, _, C, _ = data
        return C*((d(b)-d(s))/(b-s) if b>s else slope(b)) - L

    if not rho or L >= cut:
        s = b = c = e = R
        C = CR
        regime = 'hidden' if R == T else 'unipolar'
    else:
        # The first candidate is the boundary of the s=0 family.
        median = acos((1+cos(z*T))/2) / z
        def top0(b):
            return point(b, 1-cos(z*b))[-1] - cap
        b0 = median if top0(median) <= 0 else bisect(top0, ZERO, median)
        first = point(b0, 1-cos(z*b0))
        if secant(first) >= 0:
            data = first
        else:
            def outer(b):
                if b == b0:
                    return secant(first)
                if b == R:
                    return cut - L
                return secant(capped(b))
            data = capped(bisect(outer, b0, R))
        s, b, c, e, C, top = data
        assert top <= cap + TOL and (abs(e-T) < TOL or abs(top-cap) < TOL)
        assert secant(data) >= -TOL and (s<TOL or abs(secant(data)) < TOL)
        if s < TOL:
            s = ZERO
        if abs(e-T) < TOL:
            e = T
        regime = ('early' if s else 'full') + ('_capped' if e<T else '_balanced')
    assert -TOL <= s <= b+TOL and b <= c+TOL and c <= e+TOL and e <= T+TOL

    def moment(v,r):
        return (sin(v*r) - v*r*cos(v*r)) / v**3
    def loss(v,j):
        return moment(v,j)+moment(v,s)-2*moment(v,b)
    def mass(v,x,y):
        return (cos(v*x)-cos(v*y)) / v**2

    score = (a*mass(w,c,T) - cap*mass(z,e,T) - L*(loss(w,c)+loss(z,e)))/2
    balance = max(abs(mass(w,s,b)-mass(w,b,c)),abs(mass(z,s,b)-mass(z,b,e)))
    assert balance < TOL and score >= -TOL

    # Independent quadrature of the signed and absolute payoffs for the
    # candidate pair. Inactive part follows the exact mask.  The remaining
    # breakpoints isolate both gain ramp ends and the command switch.
    def P(r):
        return C*d(r) if r < s else C*d(b)+L*(r-b)
    def f(r):
        return C - P(min(c,r))
    def g(r):
        return C + P(min(e,r))
    def field(r):
        return X(r)*f(r)-Y(r)*g(r)
    def signed(r):
        return (-1 if r < b else 1) * field(r)
    nodes = sorted(set([s,b,c,e,T]))
    if regime == 'hidden':
        direct = absolute = ZERO
    else:
        direct = mp.quad(signed, nodes) / 2
        absolute = mp.quad(lambda r: abs(field(r)), nodes) / 2
    gap = max(abs(direct-score),abs(absolute-score))
    assert gap < TOL, (regime,direct,absolute,score,gap)
    for r in [ZERO,s,b,c,e,T]:
        assert a-TOL <= f(r) <= cap+TOL and a-TOL <= g(r) <= cap+TOL
    return dict(lam=lam,mu=mu,T=T,rho=rho,threshold=d(T),R=R,rate_scale=cut,
                relative_rate=fraction if rho else '',L=L,regime=regime,
                s=s,b=b,c=c,e=e,C=C,switch_elapsed=T-b,stop_elapsed=T-s,
                energy=(T-s)/4,score=score,bal_residual=balance,quad_gap=gap)



def grid_lp(lam, mu, T, rho, L, n):
    """No certificate times, response ratio or restrictions on the input shape.

    Dualize the finite minimax game. The primal LP minimizes one half
    the trapezoidally weighted l1 norm of X*f - Y*g, using neighboring
    differences for the gain constraints. The zero kernel node at r=0
    is omitted; each gain can extend by its first value. As in DriveLab 05,
    shift each gain by 1-rho and scale its displacement by 1e-3.
    """
    w, z = np.sqrt([lam, mu])
    h = T/n
    r = np.arange(1,n+1)*h
    weights = np.ones(n)
    weights[-1] = .5
    x = np.sin(w*r)/w
    y = np.sin(z*r)/z
    scale = 1e-3
    const = (1-rho)*(x-y)/scale
    lim = 2*rho/scale
    diff = diags([-np.ones(n-1),np.ones(n-1)],[0,1],shape=(n-1,n),format='csr')
    D = vstack([diff,-diff],format='csr')
    both = block_diag((D,D),format='csr')
    M = hstack((diags(x),-diags(y)),format='csr')
    constraints = vstack([hstack([M,-eye(n)]), hstack([-M,-eye(n)]),
        hstack([both, scipy.sparse.csr_matrix((4*(n-1),n))])],format='csr')
    rhs = np.r_[-const,const,np.full(4*(n-1), L*h/scale)]
    cost = np.r_[np.zeros(2*n),weights]
    res = linprog(cost,A_ub=constraints,b_ub=rhs,
        bounds=[(0.,lim)]*(2*n)+[(0.,None)]*n,method='highs-ds',
        options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10})
    if not res.success:
        raise RuntimeError(res.message)
    F, G = res.x[:n], res.x[n:2*n]
    value = .5*h*scale*res.fun
    back = .5*h*scale*math.fsum(weights*np.abs(const+x*F-y*G))
    error = scale * max(0.,np.max(constraints@res.x-rhs),np.max(res.x[:2*n]-lim),-np.min(res.x))
    gap = abs(value-back)
    assert error < 2.e-11 and gap < 2.e-12 and value >= -2.e-13
    return value, gap, error


def cases():
    for i,q in enumerate([0,.25,.5,.75,.875,.9375,.96875,.984375,1,1.1]):
        yield 'main%02d'%i, (.5,.605,.8,.02,q), (128,512,1024,2048)
    for i,q in enumerate([.9875,.99375,.996875]):
        yield 'zoom%02d'%i, (.5,.605,.8,.02,q), (1024,2048,4096)
    for i,p in enumerate([
        (.5,.605,.8,0,.02),
        (.5,.605,.8,.001,0),
        (.5,.605,.8,.001,.22),
        (.5,.605,.8,.001,.7),
        (.5,.605,.8,.001,1),
        (.5,.605,.8,.001,1.4),
        (.12,.94,.68,.008,.58),
        (.12,.94,.68,.008,.86),
        (.12,.94,.68,.06,.36),
        (.12,.94,.68,.06,.8),
        (.25,1,.8,.9,.73),
        (.25,1,.8,.9,1.1),
        (.13,.35,.28,.02,.62),
        (.83,.95,.41,.00035,.72),
    ]):
        yield 'test%02d'%i, p, (128,512,1024,2048)


def main():
    OUT.mkdir(exist_ok=True)
    with (OUT/'comparison.csv').open('w',newline='') as fp, (OUT/'comparison.log').open('w') as log:
        def out(*args):
            print(*args,file=log,flush=True)
        out('Python',platform.python_version(),'NumPy',np.__version__,
            'SciPy',scipy.__version__,'mpmath',mp.__version__)
        out('Continuous model', mp.mp.dps,'decimal digits,',STEPS,'bisection steps per solve.')
        out('Grid LP: trapezoidal weights, primal epigraph, HiGHS dual simplex.')
        out('Both use command peak 0.5. Times s,b,c,e are remaining times.')
        out('relative_rate = L / rate_scale, rate_scale = (1-rho)/(1-d(R))*d_prime(R).')
        out('Blank relative rate at rho=0. Blank relative errors when V=0.')
        out('All numbers are diagnostics, not proofs of continuous-time error bounds.')
        out('case regime L s b c e V; N Vn absolute_error relative_error')
        results=[]
        certificates=[]
        for name, params, sizes in cases():
            ct=continuous(*params)
            certificates.append(ct)
            out(name,ct['regime'],*(mp.nstr(ct[k],12) for k in ('L','s','b','c','e','score')))
            args=[float(ct[k]) for k in ('lam','mu','T','rho','L')]
            v=float(ct['score'])
            for n in sizes:
                val,gap,error=grid_lp(*args,n)
                ae=abs(v-val)
                rel=ae/v if v>0 else ''
                out(' ',n,'%.13e'%val,'%.4e'%ae,'%.6e'%rel if rel!='' else '--')
                row={'case':name,**{k:mp.nstr(q,22) if isinstance(q,mp.mpf) else q
                                    for k,q in ct.items()},
                     'n':n,'grid_value':val,'absolute_error':ae,'relative_error':rel,
                     'lp_backsub_gap':gap,'lp_constraint_violation':error}
                if not results:
                    writer=csv.DictWriter(fp,fieldnames=list(row))
                    writer.writeheader()
                writer.writerow(row)
                fp.flush()
                results.append(row)
        out('Scenarios',len(certificates),'LPs',len(results))
        out('maximum quadrature gap',mp.nstr(max(x['quad_gap'] for x in certificates),8))
        out('maximum balance residual',mp.nstr(max(x['bal_residual'] for x in certificates),8))
        for k in ('lp_backsub_gap','lp_constraint_violation'):
            out('maximum '+k,max(x[k] for x in results))
        for kind in ('main','zoom','test'):
            for n in sorted({r['n'] for r in results if r['case'].startswith(kind)}):
                rr=[r for r in results if r['case'].startswith(kind) and
                    r['n']==n and r['relative_error']!='']
                errs=[r['relative_error'] for r in rr]
                out('positive cases',kind,n,len(errs),'max_rel',max(errs),'median_rel',np.median(errs))
        zoom=[float(r['score']) for r in results if r['case'].startswith('zoom') and r['n']==4096]
        out('three continuous zoom values',zoom)
        out('continuous halving ratios',zoom[0]/zoom[1],zoom[1]/zoom[2])
        out('continuous 3-point slope',np.polyfit(np.log([.0125,.00625,.003125]),np.log(zoom),1)[0])


if __name__=='__main__':
    main()
