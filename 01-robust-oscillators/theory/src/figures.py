"""Analytic and numerical figures for the manuscript (float graphics)."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import numpy as np
base=Path(__file__).resolve().parents[1]
out=base/'fig';out.mkdir(exist_ok=True)
with (base/'results'/'comparison.csv').open() as fp:
    rows=[{k: v if k in ('case','regime') else (float(v) if v else np.nan) for k,v in row.items()}
          for row in csv.DictReader(fp)]
cases={row["case"]:row for row in rows}
ink,blue,rust,light,muted='#183750','#00796F','#B84625','#D7E3EA','#688595'
plt.rcParams["pdf.fonttype"]=42
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9.7,'text.color':ink,
    'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#A8BEC8',
    'axes.labelcolor':ink,'xtick.color':ink,'ytick.color':ink,'axes.titlecolor':ink,
    'axes.titleweight':'bold','axes.titlelocation':'left','axes.titlepad':8,
    'axes.axisbelow':True,'axes.grid':True,'grid.color':light,'grid.alpha':.75,
    'svg.hashsalt':'DriveLab-06','svg.fonttype':'path','legend.frameon':False})
def save(f,name):
    f.savefig(out/(name+'.svg'),bbox_inches='tight',pad_inches=.07,metadata={'Date':None})
    f.savefig(out/(name+".pdf"),bbox_inches="tight",pad_inches=.07,metadata={"CreationDate":None,"ModDate":None})
    plt.close(f)

fig,axes=plt.subplots(3,1,figsize=(7.05,2.58),sharex=True,gridspec_kw={'hspace':.22})
for ax,id,tag in zip(axes,['main03','test03','test04'],['A','B','C']):
    row=cases[id]
    a,b=row['switch_elapsed'],row['stop_elapsed']
    ax.grid(False);ax.set_ylim(-.71,.76);ax.set_yticks([])
    ax.set_xlim(-.005,.805)
    for k in ('bottom','left'):ax.spines[k].set_visible(False)
    ax.axhline(0,c=muted,alpha=.65,lw=.9)
    ax.axhline(0,xmin=(b+.005)/.81,xmax=.805/.81,c=ink,lw=2.0)
    ax.set_ylabel(tag,rotation=0,weight='bold',labelpad=10,va='center')
    for left,right,y,col in [(0,a,.5,blue),(a,b,-.5,rust)]:
        if right-left<1e-10:continue
        ax.fill_between([left,right],0,y,color=col,alpha=.14)
        ax.plot([left,left,right,right],[0,y,y,0],color=col,lw=2,solid_capstyle='butt')
    ax.text(.797,.22,'$\\rho$ = '+f"{100*row['rho']:g}%",ha='right',fontsize=9)
    if a!=b:ax.text(a+.009,.24,f'{a:.4f}',color=blue,fontsize=9)
    ax.text(b+.009,-.47,f'{b:.4f}',color=rust if a!=b else blue,fontsize=9)
    if tag!='C':ax.tick_params(bottom=False)
axes[-1].set_xlabel('Elapsed time after frame 2')
axes[-1].set_xticks(np.arange(0,0.81,.1))
save(fig,'pulses')

def kernels(r,w,z):
    x=np.sin(w*r)/w
    y=np.sin(z*r)/z
    return x,y,(x-y)/np.where(r==0,1,x+y)
d=cases['main03']
w,z=np.sqrt([d['lam'],d['mu']]);T=d['T']
s,b,c,e,C,L=[d[k] for k in ('s','b','c','e','C','L')]
r=np.linspace(0,T,1401)
X,Y,rel=kernels(r,w,z)
def p(a):
    return C*np.where(a<s,kernels(a,w,z)[2],kernels(b,w,z)[2])+L*np.where(a<s,0,a-b)
f=C-p(np.minimum(r,c));g=C+p(np.minimum(r,e))
res=1e4*(X*f-Y*g)
fig,(a,h)=plt.subplots(1,2,figsize=(7.2,2.58),gridspec_kw={'wspace':.39})
a.set_title('A   Gain witnesses',fontsize=10.5)
a.plot(r,f,color=blue,lw=2,label='$f$')
a.plot(r,g,color=rust,lw=2,label='$g$')
a.axhline(.98,color=muted,lw=.9,ls='--')
a.set_xlabel('Time remaining  $r$');a.set_ylabel('Gain')
a.set_yticks([.98,.983,.986,.989,.992])
a.set(xlim=(0,.8),ylim=(.9794,.9936))
a.legend(loc='upper left',ncols=2,fontsize=9)
h.set_title('B   Residual at the saddle',fontsize=10.5)
h.set_xlabel('Time remaining  $r$');h.set_ylabel(r'$10^4 (Xf - Yg)$')
h.axhline(0,color=ink,lw=.8)
h.fill_between(r,res,0,where=(r>b),color=blue,alpha=.16)
h.fill_between(r,res,0,where=(r<=b)&(r>s),color=rust,alpha=.18)
h.plot(r,res,c=ink,lw=1.65)
h.set_xlim(.465,.805)
for pos,txt in ((s,'$s$'),(b,'$b$')):
    h.axvline(pos,color=muted,ls='--',lw=1)
    h.text(pos+.005,max(res)*.8,txt)
a.axvline(s,color=muted,ls='--',lw=1)
save(fig,'witness')

fig,(a,h)=plt.subplots(1,2,figsize=(7.15,2.6),gridspec_kw={'wspace':.45})
def moment(v,t):
    return (np.sin(v*t)-v*t*np.cos(v*t))/v**3
def mass(v,t):
    return (np.cos(v*t)-np.cos(v*T))/v**2
sweep=np.linspace(.29,.80,1000)
B=np.arccos((np.cos(z*sweep)+np.cos(z*T))/2)/z
C0=np.arccos(2*np.cos(w*B)-np.cos(w*sweep))/w
def loss(v,j):
    return moment(v,j)+moment(v,sweep)-2*moment(v,B)
score=((1-d['rho'])*mass(w,C0)-L*(loss(w,C0)+loss(z,T)))/2
a.set_title('A   Stop-only score',fontsize=10.5)
a.plot(T-sweep,score*1e5,c=blue,lw=1.9)
a.axhline(0,color=muted,lw=.9)
a.scatter([T-s],[d['score']*1e5],c=rust,s=36,zorder=6)
a.set(xlabel='Command duration  $T-s$',ylabel=r'$10^5\,\Phi$',xlim=(0,.51))
a.annotate('0.2577',(T-s,d['score']*1e5),xytext=(8,-16),textcoords='offset points',color=rust)
h.set_title('B   Grid LP vs continuous value',fontsize=10.5)
for kind,label,col,marker in [('main','Main',blue,'o'),('zoom','Near cutoff',rust,'D'),('test','Additional',ink,'s')]:
    sel=[r for r in rows if r['case'].startswith(kind) and r['score']>0]
    ns=sorted({r['n'] for r in sel})
    vals=[max(r['relative_error'] for r in sel if r['n']==n) for n in ns]
    h.loglog(ns,vals,color=col,marker=marker,label=label,ms=4,lw=1.45)
h.set_xlabel('Subintervals  $N$');h.set_ylabel('Max. relative error')
h.set_xticks([128,512,1024,2048,4096],['128','512','1024','2048','4096'])
h.minorticks_off()
h.tick_params(axis='x',labelsize=8)
h.legend(fontsize=8.2,loc='lower left',borderpad=.15,handlelength=1.3)
save(fig,'check')


with (base/'results'/'challenge.csv').open() as f:
    more=[{k:float(v) for k,v in r.items() if k!='regime'} for r in csv.DictReader(f)]
fig,(a,h)=plt.subplots(1,2,figsize=(7.35,2.7),gridspec_kw={'wspace':.38})
a.set_title('A   Best comparator / grid optimum',fontsize=9.5)
rows=[r for r in more if r["n"]==1024]
xx=sorted({r["amp_frac"] for r in rows}); yy=sorted({r["q"] for r in rows})
Z=np.full((len(yy),len(xx)),np.nan)
for i,y in enumerate(yy):
    for j,x in enumerate(xx):
        sub=[r for r in rows if r["amp_frac"]==x and r['q']==y and r['score']>0]
        if sub: Z[i,j]=min(r['menu']/r['free'] for r in sub)
a.grid(False)
a.imshow(Z,cmap=matplotlib.colors.LinearSegmentedColormap.from_list("c",[rust,"#f8c9a9","#f5eee4","#c4ece6"]),vmin=.75,vmax=1,aspect='auto')
for i,y in enumerate(yy):
    for j,x in enumerate(xx):
        v=Z[i,j]
        a.text(j,i,"off" if np.isnan(v) else f'{v:.3f}'.lstrip('0') if v<.9995 else "1.00",color="white" if v<.80 else ink,ha='center',va='center',fontsize=7.8,weight='bold' if v<.95 else 'normal')
a.set_xticks(np.arange(len(xx)),[str(x).lstrip("0") for x in xx],fontsize=8.3)
a.set_yticks(np.arange(len(yy)),['0','.35','.75','1.15'],fontsize=8.6)
a.tick_params(length=0)
a.set(xlabel=r'$\rho/d(T)$',ylabel=r'$L/L_R$')
h.set_title('B   Implementing the pulse',fontsize=9.5)
for n,ls in [(256,'--'),(1024,'-')]:
    for name,color,lab in [('sample',rust,'Nearest'),('average',blue,'Average')]:
        x=sorted(r[name]/r['free'] for r in more if r['score']>0 and r['n']==n)
        h.plot(np.arange(1,13),x[:12],marker='.' if name=='sample' else None,ls=ls,c=color,label=f'{lab}, {n}',lw=1.6)
h.set(xlim=(.6,12.4),ylim=(-.04,1.046),xlabel="Rank among 78 positive cases",ylabel="Fraction of grid optimum")
h.set_xticks([1,3,6,9,12])
h.legend(loc='lower right',fontsize=8,handlelength=1.6)
save(fig,'challenge')
