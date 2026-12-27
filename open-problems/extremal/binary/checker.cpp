// Fixed-point directed interval arithmetic. Every bound is exact.
// Compile with g++ -std=c++20 -O3 checker.cpp -o checker.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
using namespace std;
using i64=long long;
using i128=__int128_t;
constexpr int bits=38;
constexpr i64 Q=1LL<<bits;
constexpr i64 LIM=(1LL<<62)-1;
i64 small(i128 x){if(x < -LIM || x>LIM)throw overflow_error("overflow");return i64(x);}
i64 floorq(i128 x,i64 y){if(y<=0)throw domain_error("nonpositive denominator");return small(x>=0?x/y:-((-x+y-1)/y));}
i64 mulq(i128 x){return small(x>=0?x>>bits:-((-x+Q-1)>>bits));}
struct I {
 i64 l=0,h=0;
 I()=default;
 I(int n):l(small(i128(n)*Q)),h(l){}
 I(i64 a,i64 b):l(a),h(b){if(l>h||l<-LIM||h>LIM)throw domain_error("interval");}
 double lo()const{return double(l)/Q;}
 double hi()const{return double(h)/Q;}
 i64 mid()const{return (l+h)/2;}
 I center()const{return I(mid(),mid());}
};
I frac(i64 a,i64 b){return {floorq(i128(a)*Q,b),-floorq(-i128(a)*Q,b)};}
I operator-(I a){return {-a.h,-a.l};}
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return a+-b;}
I operator*(I a,I b){
 if(a.l>=0&&b.l>=0)return {mulq(i128(a.l)*b.l),-mulq(-i128(a.h)*b.h)};
 i128 t=i128(a.l)*b.l,u=i128(a.l)*b.h,v=i128(a.h)*b.l,w=i128(a.h)*b.h;
 return {mulq(min({t,u,v,w})),-mulq(-max({t,u,v,w}))};
}
I operator/(I a,I b){
 if(b.l<=0)throw domain_error("division");
 return {floorq(i128(a.l)*Q,a.l>=0?b.h:b.l),-floorq(-i128(a.h)*Q,a.h>=0?b.l:b.h)};
}
I sq(I a){if(a.l>=0)return a*a;if(a.h<=0)return (-a)*(-a);return I(0,-mulq(-i128(max(-a.l,a.h))*max(-a.l,a.h)));}
I imax(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I imin(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I F1(I s){return imin(frac(1,2)+7*s,imin(frac(78,100)+frac(19,10)*s,1+frac(83,100)*s+frac(1,10)*sq(sq(s))));}
I F2(I s,I z){return frac(297,100)+s*(frac(-27,10)+s*(frac(26,10)+s*(frac(-16,10)+s*frac(6,10))))+(frac(7,10)-s*frac(55,100))*sq(2*z-1);}
constexpr int terms=16;
// Truncated series in Section 8, lower bounds after removing the quadratic term.
I A(I u){
 I f=0;
 for(int k=terms;k>=2;k--){
   f=frac(1,k*(k+1))+u*f;
 }
 return f;
}
I B(I v){
 I g=0;
 for(int k=terms;k>=2;k--)g=frac(1,k+1)+v*g;
 return g;
}
long long tested=0;
struct R {I U,V,u,v;};
// p=s*z+(1-s)*t, U=z/p, V=z/(1-(1-s)*t), u=sU, v=sV.
// Intersect natural interval evaluation with [0,1] or cap at 12.
I ratio(I x,I y,int m) {
 if(y.h<=0)return {0,m*Q};
 return {x.l>=i128(m)*y.h?m*Q:floorq(i128(x.l)*Q,y.h),x.h>=i128(m)*y.l?m*Q:-floorq(-i128(x.h)*Q,y.l)};
}
R ratios(I s,I z,I t) {
 I f=1-s;
 I p=imin(1,s*z+f*t), r=1-f*t;
 I U=ratio(z,p,12),V=ratio(z,r,12),u=ratio(s*z,p,1),v=ratio(s*z,r,1);
 U.h=min(U.h,ratio(1,s,12).h);
 return {U,V,u,v};
}
bool cur_ok(I s,I z,I t){
 R a=ratios(s,z,t),b=ratios(s,1-z,1-t);
 I U=a.U,V=a.V,u=a.u,v=a.v,W=b.U,Y=b.V,w=b.u,y=b.v;
 I su=sq(U),sw=sq(W),sum=su+sw;
 I L=su*A(u)+sw*A(w)+sq(V)*B(v)+sq(Y)*B(y);
 I K=(sum+U*(1-u)*Y+W*(1-w)*V)*frac(1,2)+L;
 auto f1=F1(s);
 if(K.l<F2(s,z).h)return false;
 I F=(U+W)*frac(1,2)+s*L;
 if(F.l<f1.h && L.l<7*Q)return false;
 // G/s^2 = L+U^2/2 + (W+Y(1-u^2))/(2s)
 I G=s*(L+su*frac(1,2)-U*f1)+(W+Y*(1-sq(u)))*frac(1,2);
 return G.l>=0 || (s*(L-sq(f1)*frac(1,2))+W*frac(1,2)).l>=0;
}
void curvature(array<I,3>x,int h=0){
 tested++;
 if(cur_ok(x[0],x[1],x[2]))return;
 if(h>=80){
   for(I a:x)fprintf(stderr,"[%.12g,%.12g] ",a.lo(),a.hi());
   fprintf(stderr," after %lld nodes\n",tested);
   exit(1);
 }
 int i=h%3; auto y=x; y[i].l=x[i].h=x[i].mid();
 curvature(x,h+1); curvature(y,h+1);
}
using Box=array<I,5>;
struct Edge {
 I s,k,f; array<I,2> dk,df;
};
I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
I kpol(I s){return frac(297,100)+s*(frac(-27,10)+s*(frac(26,10)+s*(frac(-16,10)+s*frac(6,10))));}
Edge edge(I x,I y,bool grad){
 I s=imin(1,x+y),z=x-y,m=frac(7,10)-s*frac(55,100);
 I k=imax(0,sq(s)*kpol(s)+m*sq(z));
 array<I,3> h{frac(1,2)+7*s,frac(78,100)+frac(19,10)*s,1+frac(83,100)*s+frac(1,10)*sq(sq(s))};
 I e=imin(h[0],imin(h[1],h[2]));
 I g=s*e-k;
 I f=1/(1+imax(0,g));
 Edge r{s,k,f,{},{}};
 if(!grad)return r;
 I dk=s*(frac(594,100)+s*(frac(-81,10)+s*(frac(104,10)+s*(-8+s*frac(36,10)))))-frac(55,100)*sq(z);
 r.dk={dk+2*m*z,dk-2*m*z};
 if(g.h>=0){
  array<I,3> q{frac(1,2)+14*s,frac(78,100)+frac(38,10)*s,1+frac(166,100)*s+frac(5,10)*sq(sq(s))};
  I de; bool have=false;
  for(int j=0;j<3;j++)if(h[j].l<=e.h){de=have?hull(de,q[j]):q[j];have=true;}
  if(!have)throw logic_error("empty minimum");
  for(int i=0;i<2;i++){
    I u=(r.dk[i]-de)*sq(f); r.df[i]=(g.l<=0?hull(0,u):u);
  }
 }
 return r;
}
constexpr int knot[][2]={{275,0},{410,0},{450,99},{480,182},{500,236},{540,327},{565,387},{600,456},{630,508},{670,568},{730,619},{850,830}};
struct Tile{
 I range,origin,start,slope;
 Tile(int i){
  origin=frac(knot[i][0],1000);range=I(origin.l,frac(knot[i+1][0],1000).h);
  start=frac(knot[i][1],1000);
  slope=frac(knot[i+1][1]-knot[i][1],knot[i+1][0]-knot[i][0]);
 }
 I C(I w)const{return start+(w-origin)*slope;}
};
I invB=frac(10000,13863);
// J after optimizing t. If requested and direct interval evaluation does not
// yet certify positivity, also enclose every one-sided derivative of J.
I objective(const Box &x,int n,const Tile &tile,Box *der){
 auto[a,b,c,d,w]=x;
 I T=1-w,C=tile.C(w),D=(1-C)*invB;
 I V=frac(5,12);
 for(int i=0;i<4;i++)V=V-sq(x[i])*(frac(1,4)+x[i]*frac(1,6));
 I v=imax(frac(1,4),V),A=C/v;
 Edge E[3]{};
 if(n>=2)E[0]=edge(a,b,der);
 E[1]=edge(b,c,der);
 if(n>=3)E[2]=edge(c,d,der);
 I f0=E[0].f,f1=E[1].f,f2=E[2].f;
 I t=imin(T,imax(0,(T+w*(c-b+(a*f0-d*f2)/f1))*frac(1,2)));
 I p[4]={w*a,w*b+t,0,w*d};
 p[2]=w*c+imax(0,T-t);
 I K=1,S=0,F=0;
 for(int i=0;i<3;i++){
   K=K+E[i].k*E[i].f;S=S+E[i].s*E[i].f;
   F=F+p[i]*p[i+1]*E[i].f;
 }
 I J=D*K+A*S-16*w*F;
 if(!der||J.l>0)return J;
 I r[4]={f0*p[1],f0*p[0]+f1*p[2],f1*p[1]+f2*p[3],f2*p[2]};
 I FW=-imax(r[1],r[2]);
 for(int i=0;i<4;i++)FW=FW+x[i]*r[i];
 auto &g=*der;
 g[4]=tile.slope*(S/v-invB*K)-16*(F+w*FW);
 I h=A*S/v;
 if(V.h<Q/4)h=0;else if(V.l<=Q/4)h=hull(h,0);
 for(int i=0;i<4;i++)g[i]=h*x[i]*(1+x[i])*frac(1,2)-16*sq(w)*r[i];
 for(int i=0;i<3;i++){
  Edge e=E[i];
  I u=A*e.s+D*e.k-16*w*p[i]*p[i+1];
  for(int j=0;j<2;j++)g[i+j]=g[i+j]+e.f*(A+D*e.dk[j])+e.df[j]*u;
 }
 return J;
}
// Coordinates a,b,c,d,W, with inactive masses set equal to zero.
void paths(Box x,int n,const Tile &tile,int depth=0){
 tested++;
 i64 tot=x[0].l+x[1].l+x[2].l+x[3].l;
 if(tot>Q)return;
 for(int i=0;i<4;i++)x[i].h=min(x[i].h,x[i].l+Q-tot);
 Box g,ref;
 if(objective(x,n,tile,&g).l>0)return;
 i64 tops=x[0].h+x[1].h+x[2].h+x[3].h;
 bool cut=false;
 for(int i=0;i<5;i++){
  if(x[i].l==x[i].h)continue;
  if(g[i].l>=0){
    if(i<4)tops-=x[i].h-x[i].l;
    x[i].h=x[i].l; cut=true;
  } else if((i==4||tops<=Q)&&g[i].h<=0){x[i].l=x[i].h;cut=true;}
 }
 if(depth>=109){
  for(I a:x)fprintf(stderr,"[%.12g,%.12g] ",a.lo(),a.hi());
  fprintf(stderr,"after %lld nodes\n",tested);
  exit(1);
 }
 if(cut)return paths(x,n,tile,depth+1);
 i128 best=0; int idx=-1;
 I rem=0;
 for(int i=0;i<5;i++){
   ref[i]=(i==4||tops<=Q)?x[i].center():I(x[i].l,x[i].l);
   I d=x[i]-ref[i];
   rem=rem+g[i]*d;
   i128 score=i128(x[i].h-x[i].l)*max(-g[i].l,g[i].h);
   if(score>best)best=score,idx=i;
 }
 I J=objective(ref,n,tile,nullptr);
 if((J+rem).l>0)return;
 if(idx<0||x[idx].h-x[idx].l<=1){
   for(I a:x)fprintf(stderr,"[%.12g,%.12g] ",a.lo(),a.hi());
   fprintf(stderr,"stuck after %lld nodes, J=%.12g\n",tested,J.lo());
   exit(1);
 }
 Box y=x; y[idx].l=x[idx].h=x[idx].mid();
 paths(x,n,tile,depth+1);paths(y,n,tile,depth+1);
}
// Edges with both z variables equal to zero.
void pure(const Tile &tile){
 for(int i=0;i<64;i++){
  i64 lo=tile.range.l,q=tile.range.h-lo;
  I w(lo+i*q/64,lo+(i+1)*q/64), C=imax(0,tile.C(w)),D=(1-C)*invB;
  for(int j=0;j<128;j++){
   I s(j*Q/128,(j+1)*Q/128);
   I upper=frac(5,12)-sq(s)*(frac(1,8)+s*frac(1,24));
   I res=C/upper+s*(D*kpol(s)-4*sq(w)*w);
   if(res.l<0)throw logic_error("pure edges");
  }
 }
}
// Run every certificate (other than the Bernstein part in bernstein.py).
int main(){
 I z{0,Q};
 {
  curvature({z,z,z});printf("Curvature OK, %lld cells\n",tested);
 }
 for(int i=0;i<11;i++){
  Tile tile(i);pure(tile);
  for(int n=1;n<=3;n++){
   tested=0;
   paths({n>=2?z:I(0),z,z,n>=3?z:I(0),tile.range},n,tile);
   printf("Tile %d length %d paths OK %lld\n",i,n,tested);fflush(stdout);
  }
 }
}
