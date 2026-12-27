// Single-terminal spring study. r = remaining fraction, unit input peak.
// Core: P=t least-favorable centered gain at the change of sign; its
// continuation clip(t+ell*(r-b),-rho,rho) exactly maximizes signed support.
#include <cmath>
#include <algorithm>
#include <array>
#include <cassert>
using namespace std;
using D=double;
struct Pulse {D s,b;};
struct K {
 D w,k,ca[21],cb[21]; // K''+2kK'+w²K=0; Taylor series K=sum c_n r^n
 K(D w,D k):w(w),k(k){
  D prev=0,cur=1;
  for(int n=1;n<=20;n++){
   ca[n]=cur/(n+1);cb[n]=cur/(n+2);
   D next=(-2*k*n*cur-w*w*prev)/((n+1)*n);
   prev=cur; cur=next;
  }
 }
 D A(D r)const {D a=ca[20];for(int j=19;j>0;j--)a=a*r+ca[j];return r*r*a;}
 D B(D r)const {D a=cb[20];for(int j=19;j>0;j--)a=a*r+cb[j];return r*r*r*a;}
 D inv(D y)const {return 2/w*asin(w*sqrt(max(0.,y)*.5));} // k=0
};
struct Wave{
 int n;D end[8],v[8],b;
 void add(D x,D a){if(x<=(n?end[n-1]:0))return;end[n]=x;v[n]=a;if(a<0)b=x;n++;}
 Wave(Pulse u,int N=0, int mode=0,D lag=0):n(0),b(0){
  D s=u.s,z=u.b;
  if(N<=0||mode==0){add(s-lag,0);add(z-lag,-1);add(1-lag,1);add(1,0);return;}
  if(mode==1){add(round(s*N)/N-lag,0);add(round(z*N)/N-lag,-1);add(1-lag,1);add(1,0);return;}
  int i=floor(s*N),j=floor(z*N);
  add(D(i)/N-lag,0);
  if(i==j){if(i<N)add(D(i+1)/N-lag,2*(i+1-z*N)-(i+1-s*N));}
  else {add(D(i+1)/N-lag,s*N-i-1);add(D(j)/N-lag,-1);if(j<N)add(D(j+1)/N-lag,1-2*(z*N-j));}
  add(1-lag,1);add(1,0);
 }
};
struct Resp{
 const K &a;const Wave &q;
 D x[8],y[8],A,B;
 Resp(const K &a,const Wave &q):a(a),q(q){
  A=0;B=0;D u=0,v=0;
  for(int i=0;i<q.n;i++){
    x[i]=A-q.v[i]*u; y[i]=B-q.v[i]*v;
    u=a.A(q.end[i]);v=a.B(q.end[i]);A=x[i]+q.v[i]*u;B=y[i]+q.v[i]*v;
  }
 }
 D p(D r)const {if(r<=0)return 0;if(r>=1)return A;int i=0;while(q.end[i]<r)i++;return x[i]+q.v[i]*a.A(r);}
 D m(D r)const {if(r<=0)return 0;if(r>=1)return B;int i=0;while(q.end[i]<r)i++;return y[i]+q.v[i]*a.B(r);}
 D loss(D rho,D ell)const {
  if(rho==0)return 0;
  if(ell==0||q.b==0||q.b==1)return rho*abs(A);
  // parameterize a ramp by its clipping point l instead of its center
  D w=2*rho/ell,lo=max(-w,q.b-w),hi=q.b;
  D left=p(q.b-w),right=p(q.b);
  if(right-left>=0)hi=lo;else if(p(q.b+w)-right<=0)lo=hi;else{
   for(int i=0;i<48;i++){D a=(lo+hi)*.5;
    if(p(a+w)-p(a)<0)lo=a;else hi=a;
   }
  }
  D l=(lo+hi)*.5,h=l+w;
  return max(0.,rho*(A-p(h)-p(l))+(-rho-ell*l)*(p(h)-p(l))+ell*(m(h)-m(l)));
 }
};
struct Design{
 D z,w,rho,L,k,R,LR,median,crit,Lc;
 K X,Y;
 Design(D p,D delta,D rho,D L,D damp=0):z(p),w(p/sqrt(1+delta)),rho(rho),L(L),k(damp*w),X(w,k),Y(z,k){
  crit=d(1);Lc=(1-rho)/(1-crit)*der(1);
  R=rho>=crit?1:0;
  if(rho>0&&rho<crit){
   D lo=0,hi=1;
   for(int i=0;i<51;i++){D r=(lo+hi)*.5;if(d(r)<rho)lo=r;else hi=r;}
   R=(lo+hi)/2;
  }
  LR=(1-rho)/(1-d(R))*der(R);
  if(k==0)median=Y.inv(Y.A(1)*.5);
  else{
   D lo=0,hi=1;for(int i=0;i<51;i++){D r=(lo+hi)*.5;if(Y.A(r)<.5*Y.A(1))lo=r;else hi=r;}median=(lo+hi)/2;
  }
 }
 D d(D r)const {if(!r)return 0;D x=sqrt(w*w-k*k),y=sqrt(z*z-k*k);D a=sin(x*r)/x,b=sin(y*r)/y;return (a-b)/(a+b);}
 D der(D r)const {if(!r)return 0; D a=sin(w*r)/w,b=sin(z*r)/z;return 2*(cos(w*r)*b-cos(z*r)*a)/((a+b)*(a+b));}
 struct Contact{D s,c,e,C,G;};
 Contact point(D b,D s)const {
  D c=X.inv(2*X.A(b)-X.A(s)),e=Y.inv(2*Y.A(b)-Y.A(s));
  D D0=d(b),C=(1-rho+L*(c-b))/(1-D0);
  return {s,c,e,C,C*(1+D0)+L*(e-b)};
 }
 Contact pick(D b)const {
  D lo=Y.inv(max(0.,2*Y.A(b)-Y.A(1))),hi=b;
  Contact a=point(b,lo);
  if(a.G<=1+rho)return a;
  for(int i=0;i<45;i++){D s=(lo+hi)*.5; if(point(b,s).G>1+rho)lo=s;else hi=s;}
  return point(b,hi);
 }
 Pulse contact()const{
  assert(k==0);
  if(L>=LR||!rho)return {R,R};
  if(L==0)return {0,min(R,median)};
  D lo=0,hi=min(R,median);
  if(point(hi,0).G<=1+rho)lo=hi;
  else for(int i=0;i<49;i++){D b=(lo+hi)*.5;if(point(b,0).G<=1+rho)lo=b;else hi=b;}
  if(point(lo,0).C*d(lo)>=L*lo)return {0,lo};
  hi=R;
  for(int i=0;i<48;i++){D b=(lo+hi)*.5;Contact a=pick(b);
    if(a.C*(d(b)-d(a.s))>L*(b-a.s))hi=b;else lo=b;
  }
  auto u=pick(lo);
  return {u.s,lo};
 }
 D eval(const Wave& q,D*out=nullptr)const{
  Resp a(X,q),b(Y,q);
  D ra=a.loss(rho,L),rb=b.loss(rho,L);
  if(out){out[0]=a.A;out[1]=ra;out[2]=b.A;out[3]=rb;}
  return max(0.,abs(a.A-b.A)-ra-rb);
 }
 D val(Pulse u)const{return eval(Wave(u));}
 // Numerical comparator, full-duration one-switch. Search from grid peak,
 // include the nominal balance cusp and zero-rate solution explicitly.
 Pulse full()const {
  D win=0,t=-1;
  auto f=[&](D b){D g=val({0,b});if(g>t){win=b;t=g;}return g;};
  f(median);f(min(median,R));
  const int N=32;
  for(int j=0;j<=N;j++)f(D(j)/N);
  // even if all gaps are zero, maximize signed separation near the median
  auto obj=[&](D b){Wave q({0,b});Resp a(X,q),c(Y,q);D g=(a.A-c.A)-a.loss(rho,L)-c.loss(rho,L);if(g>t){win=b;t=g;}return g;};
  D low=max(0.,win-1./N),high=min(1.,win+1./N);
  D a=low+.381966011250105*(high-low),b=high-.381966011250105*(high-low);
  D h=obj(a),j=obj(b);
  for(int n=0;n<42;n++){
   if(h<j){low=a;a=b;h=j;b=high-.381966011250105*(high-low);j=obj(b);}
   else{high=b;b=a;j=h;a=low+.381966011250105*(high-low);h=obj(a);}
  }
  return {0,win};
 }
};
extern "C" void compute(int n,const double* data,double*out){
 #pragma omp parallel for schedule(dynamic,32)
 for(int i=0;i<n;i++){
  auto a=data+4*i;auto y=out+18*i;
  Design d(a[0],a[1],a[2],a[3]);
  Pulse u=d.contact(),v=d.full();
  y[0]=d.crit;y[1]=d.Lc;y[2]=d.R;y[3]=d.LR;y[4]=d.median;y[5]=u.s;y[6]=u.b;
  y[7]=d.eval(Wave(u),y+14);
  y[8]=d.val({0,0});y[9]=d.val({d.R,d.R});y[10]=d.val({0,d.median});
  y[11]=d.val({0,min(d.R,d.median)});y[12]=v.b;y[13]=d.val(v);
 }
}
// Fixed-time sensitivity to damping, delay, and implementation.
// A known-damping best unipolar pulse takes all cells of positive signed mass.
extern "C" void test(int n,const double*data,double*out) {
 #pragma omp parallel for schedule(dynamic,64)
 for(int i=0;i<n;i++){
  auto a=data+11*i;auto y=out+11*i;
  Design d(a[0],a[1],a[2],a[3],a[7]);
  Pulse u{a[4],a[5]},v{0,a[6]};
  int N=a[8],mode=a[9];D lag=a[10];
  y[0]=d.eval(Wave(u,N,mode,lag),y+7);
  y[1]=d.eval(Wave({0,0},N,mode,lag));
  y[2]=d.eval(Wave({d.R,d.R},N,mode,lag));
  if(N>0&&lag==0){
   D c=floor(N*d.R)/N,h=ceil(N*d.R)/N;
   y[2]=max(d.val({c,c}),d.val({h,h}));
  }
  y[3]=d.eval(Wave({0,d.median},N,mode,lag));
  y[4]=d.eval(Wave({0,min(d.R,d.median)},N,mode,lag));
  y[5]=d.eval(Wave(v,N,mode,lag));
  y[6]=d.R;
 }
}

// Step, two readouts at h and 1. Robust separation using
// (1-lambda)*x(1)-lambda*x(h), hence same per-coordinate error.
// Negative of weight against the centered gain changes sign at most once.
struct PairStep {
 const K& a; D h,off,j0,j1;
 PairStep(const K&a,D h):a(a),h(h),off(1-h),j0(a.A(1)),j1(a.A(h)){}
 D A(D t,D l)const{return l*(t>off?a.A(t-off):0)-(1-l)*a.A(t);}
 D B(D t,D l)const{return l*(t>off?a.B(t-off)+off*a.A(t-off):0)-(1-l)*a.B(t);}
 D radius(D l,D rho,D ell)const{
   D area=l*j1-(1-l)*j0;
   if(!rho||!ell||l*sin(a.w*h)<=(1-l)*sin(a.w))return rho*abs(area);
   D b=off+atan2((1-l)*sin(a.w*off),l-(1-l)*cos(a.w*off))/a.w;
   D w=2*rho/ell,lo=b-w,hi=b;
   auto P=[&](D x){return x<=0?0:(x>=1?area:A(x,l));};
   D center=P(b);
   if(center-P(lo)>=0)hi=lo;else if(P(hi+w)-center<=0)lo=hi;
   else for(int i=0;i<40;i++){D r=(lo+hi)/2;if(P(r+w)-P(r)<0)lo=r;else hi=r;}
   D x=(lo+hi)*.5,y=x+w;
   return max(0.,rho*(area-P(y)-P(x))+(-rho-ell*x)*(P(y)-P(x))+ell*(B(min(1.,y),l)-B(max(0.,x),l)));
 }
};
extern "C" void two(int n,const double* data,double*out){
 #pragma omp parallel for schedule(dynamic,32)
 for(int i=0;i<n;i++){
  auto a=data+5*i;auto y=out+2*i;
  K X(a[0]/sqrt(1+a[1]),0),Y(a[0],0);
  PairStep p(X,a[4]),q(Y,a[4]);D rho=a[2],ell=a[3];
  auto obj=[&](D l){
    D g=(1-l)*(p.j0-q.j0)-l*(p.j1-q.j1)-p.radius(l,rho,ell)-q.radius(l,rho,ell);
    if(g>y[0]){y[0]=g;y[1]=l;}return g;
  };
  y[0]=0;y[1]=0;obj(0);obj(q.j0/(q.j0+q.j1));
  D lo=0,hi=1,c=.381966011250105,d=1-c,r=obj(c),s=obj(d);
  for(int j=0;j<52;j++){
   if(r<s){lo=c;c=d;r=s;d=hi-.381966011250105*(hi-lo);s=obj(d);}
   else{hi=d;d=c;s=r;c=lo+.381966011250105*(hi-lo);r=obj(c);}
  }
 }
}
