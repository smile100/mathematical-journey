#!/usr/bin/env python3
"""Evaluate a single design in the same ideal single-terminal model. Defaults = case B."""
import argparse,math
from tworead import *
parser=argparse.ArgumentParser(description=__doc__)
for name,default,help0 in [('mass',1,'kg'),('soft',100,'softer k in N/m'),('hard',121,'stiffer k in N/m'),('ms',70,'horizon, ms'),('force',2,'command peak, N'),('rho',.02,'max gain deviation, fraction'),('rate',.15,'max gain slope per s'),('error',1,'one-sided position error, um'),('stroke',5,'one-sided travel, mm')]:
 parser.add_argument('--'+name,default=default,type=float,help=help0)
a=parser.parse_args();p=.001*a.ms*math.sqrt(a.hard/a.mass)
if not(0<a.soft<a.hard and a.mass>0 and a.force>0 and .0001<=p<=.8+1e-12 and 0<=a.rho<1 and a.rate>=0 and a.error>=0 and a.stroke>0):
 parser.error('Require positive parameters, soft<hard, rho in [0,1), rate and error nonnegative, 0.0001<=T*sqrt(k2/m)<=0.8')
t=calc(pd.DataFrame([[p,a.hard/a.soft-1,a.rho,a.rate*a.ms*.001]],columns=S))
r=t.iloc[0]
x=a.force*a.ms**2/a.mass
print('Travel bound in [0,T] (mm):',round(x*(1+a.rho)/2000,7),'OK' if x*(1+a.rho)/2000<=a.stroke else 'Check travel first')
print('rho_c, L_c (per s):',r.dc,r.lc*1000/a.ms)
print('Positive duration, negative duration, off duration (ms):',a.ms*(1-r.b),a.ms*(r.b-r.s),a.ms*r.s)
print('Method                  gap/um   error ceiling/um   passes?')
for name in base+['best','paper']:
 v=r[name]*x
 print(f'{name:20} {v:10.6f} {v/2:15.6f}       {v>2*a.error+1e-9}')
for h in [.5,.6,.65,.7,.75]:
 d=two(t,h).iloc[0];v=d.two*x
 print(f'step at {h:.2f}T,T      {v:10.6f} {v/2:15.6f}       {v>2*a.error+1e-9}   lambda={d["lambda"]:.8f}')
print('Candidate displacement sets before added error (um):')
for h in ['A','B']:
 c,s=r['mean'+h]*x,r['rad'+h]*x
 print(h,c-s,c+s)
if r.paper*x>2*a.error+1e-9:print('Decision midpoint (um):',(r.meanA-r.radA+r.meanB+r.radB)*x/2,'(A above, B below)')
