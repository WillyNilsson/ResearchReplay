// Independent deterministic spot checks of directed rounding and Bellman directions.
// Compile against ../check via -I. Uses high precision floating as diagnostics,
// not as certification. Run with C++20 undefined-behavior checks enabled.
#include "guide.hpp"
#include <random>
using F=long double;
using namespace exact;
F QI(I x){return ldexpl(F(x),-q);}
F tiny=5e-14L;
void bound(F upper,F lower,const char* where){
 if(upper+tiny<lower){
   std::cerr<<std::setprecision(21)<<where<<" failed "<<upper<<"<"<<lower<<'\n';
   std::abort();
 }
}
struct Vertex{
 int k,d;
 vector<F>a,p;
 F rem=0,Z;
 Mass m;
 Strategy b;
 Template t;
 Vertex(vector<I>w,I v,int j){
   k=w.size();d=1<<k;
   I H=accumulate(w.begin(),w.end(),v);
   rem=F(v)/H;
   m=Mass(k,w.data(),H);
   for(I x:w)a.push_back(F(x)/H);
   for(int s=0;s<d;s++){
    F P=rem/2;
    for(int i=0;i<k;i++)if(s>>i&1)P+=a[i];
    p.push_back(P);
   }
   VD u;vector<S>old;
   for(int i=0;i<k;i++){
      u.push_back(double(a[i]));
      Case c;c.init(u);c.lift(old);c.choose(12);
      if(i+1==k)t=Template(c);
      old=c.R;
   }
   t.setup((j%3)*.10+.76,(j%4)*.20,1.3);
   t.transfer(b);
   Z=-10;
   for(int f=0;f<d;f++){
     F z=0;
     for(int s=0;s<d;s++){
       F P=p[s], M=0;
       if(P<=tiny||P>=1-tiny)continue;
       for(int i=0;i<k;i++)if((f>>i)&1) M+=a[i]*(((s>>i)&1)-P);
       z+=M*M/(2*P*(1-P)*d);
     }
     for(int i=0;i<k;i++){
       F x=a[i],B=((f>>i)&1)?0:rem;
       for(int j=0;j<k;j++)
         if(j!=i&&((f>>i)&1)==((f>>j)&1))B+=a[j];
       z-=x*x*(1-x)*B/(4*(1-x+x*x*x));
     }
     Z=max(Z,z);
   }
   bound(QI(m.Z),Z,"Z");
 }
 F tangent(const Vertex&o)const{
   F y=0;
   for(int s=0;s<d/2;s++){
     F r=QI(m.r[s]);
     y-=2*(o.p[s]*logl(r)+(1-o.p[s])*log1pl(-r))/d;
   }
   bound(QI(m.H(o.m)),y,"H");
   return y;
 }
 F allowance(const Vertex&o)const{
   F D=fabsl(rem-o.rem), B=0,C=0;
   for(int i=0;i<k;i++){
     F t=fabsl(a[i]-o.a[i]);
     D+=t; B+=t*t; C+=t*(a[i]+o.a[i]);
   }
   F r=(B+D*(2*sqrtl(B)+C))/8;
   for(int s=0;s<d/2;s++)r-=4*powl(QI(m.r[s]-o.m.r[s]),2)/d;
   bound(QI(m.allowance(o.m)),r,"allowance");
   return r;
 }
 F direct(int s,int i,int j,const Vertex&o,int idx)const{
   Plane e=t.plane[s*k+i];
   F h=QI(rounded(e.h,1,Q-(Q>>21))),u=QI(rounded(e.k,1,Q-(Q>>21)));
   F A=h*h*(2-h)-log1pl(-u)-u+u*u/2;
   F B=-log1pl(-h)-h+h*h*(2*h-1)/2;
   F D=u/(1-u)+log1pl(-u)-u*u/2;
   int y=s^(1<<i);
   F Y=o.rem*(j?0:1),X=o.rem*j;
   for(int l=0;l<k;l++)if(l!=i){if((s>>l)&1)X+=o.a[l];else Y+=o.a[l];}
   F ret=A*o.a[i]-B*X-D*Y+o.a[i]*QI(b.b[s])+(j-.5L)*o.rem*QI(b.b[y]-b.b[s]);
   W l0=0,l1=0;b.dir[idx].add(o.m,i,y,d-1-s,l0,l1);
   bound(ret,ldexpl(F(j?l1:l0),-2*q),"direction");
   return ret;
 }
};
int valid=0;
void pairtest(const Vertex&x,const Vertex&y){
 int k=x.k,d=1<<k;
 F expected=x.Z+y.Z+x.tangent(y)+y.tangent(x)+x.allowance(y);
 expected-=(QI(x.b.b[0])*y.rem+QI(y.b.b[0])*x.rem)/2;
 int idx=0;
 vector<vector<F>> cost(d,vector<F>(k,1e100L));
 for(int s=0;s<d;s++)for(int i=0;i<k;i++)if(s>>i&1){
   for(int j=0;j<2;j++)cost[s][i]=min(cost[s][i],
       x.direct(s,i,j,y,idx)+y.direct(s,i,j,x,idx));
   cost[d-1-s][i]=cost[s][i];idx++;
 }
 I out=pairbound(x.m,x.b,y.m,y.b);
 if(out==BAD)return;
 valid++;
 vector<F> dist(d,1e100L);dist[0]=dist[d-1]=0;
 for(int step=0;step<d;step++){
   vector<F> old=dist;
   for(int s=0;s<d;s++)for(int i=0;i<k;i++)
     dist[s]=min(dist[s],old[s^(1<<i)]+cost[s][i]);
 }
 bound(dist[0],0,"Bellman");
 for(F z:dist)expected-=z/d;
 bound(QI(out),expected,"pairbound");
}
int main(){
 mt19937_64 rnd(0x71F789U);
 for(int j=0;j<30000;j++){
   I x=(j%3==0)?I(Q>>21)+rnd()%16384:(j%3==1)?Q-rnd()%16384:(Q>>21)+rnd()%(Q-(Q>>21)+1);
   F t=-logl(QI(x));
   bound(t,QI(logarithm.lower(x)),"lower");bound(QI(logarithm.upper(x)),t,"upper");
 }
 for(int k=1;k<=8;k++)for(int j=0;j<16;j++){
   vector<I>a,b;
   for(int i=0;i<k;i++){
    a.push_back(1000000000LL+rnd()%500000000000LL);
    b.push_back(a.back()+rnd()%500000000LL);
   }
   I r=(j%3)?rnd()%250000000000LL:0;
   Vertex x(a,r,j),y(b,r+(j%4?1000000:0),j+1);
   pairtest(x,x);pairtest(x,y);pairtest(y,y);
 }
 cout<<"Log bounds 30000, masses 256, strategy pairs 384, feasible pairs "<<valid<<", pass\n";
}
