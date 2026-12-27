#pragma once
#include "guide.hpp"
using exact::I;
using exact::W;
using exact::Q;
using exact::Mass;
using exact::Strategy;
using exact::pairbound;
using Weights=array<I,8>;
using Key=array<unsigned char,8>;
constexpr I UNIT=1000000000;
const int MAX_EXP=190;
struct Params {
 int n=0,N=0,steps=25,widest=6;
 double alpha[9]={0,.95,.97,.952,.93,.91,.89,.86,.81};
 I grid[MAX_EXP+1]{},choose[MAX_EXP+10][10]{},cap=0,tl=0,th=0;
 int first=0,last=0,relativeLo=0,relativeHi=0; int xi=0;bool ranked=false;
 void setup(int size,int b,int cut,int w,int l,int h){
   REQUIRE(size>=1&&size<=8&&0<b&&b<1000&&0<cut&&cut<=1000000&&
           1000<=w&&w<=1000000&&0<=l&&l<h&&h<=20000000);
   n=size;N=0;grid[0]=UNIT;
   if(n>1){
    I end=I(cut)*(UNIT/1000000);
    REQUIRE(end<UNIT);
    while(grid[N]>end){
      REQUIRE(N<MAX_EXP);
      auto x=max<I>(end,grid[N]*b/1000);grid[++N]=x;
    }
   }else N=1;
   first=0;last=N-1;
   cap=I(w)*(UNIT/1000000);tl=I(l)*(UNIT/1000000);th=I(h)*(UNIT/1000000);
   for(int i=0;i<=N+n;i++){
     choose[i][0]=1;
     for(int j=1;j<=n-1;j++)choose[i][j]=(i<j)?0:choose[i-1][j]+choose[i-1][j-1];
   }
   REQUIRE(choose[N+n-1][n-1]<1000000);
 }
 int idx(Key k,int low)const{
   int j=0;
   for(int i=1;i<n;i++)j+=choose[k[i]+i-1][i];
   return 2*j+low;
 }
};
struct Stats {
 long calls[10]{},pts[10]{},tested=0,failed=0,hit[32]{},missing[MAX_EXP+1]{};
 void report(const Params&p)const{
  auto us=[](I x){return x/(UNIT/1000000);};
  cout<<"n="<<p.n<<" N="<<p.N<<" W="<<us(p.cap)<<" T="<<us(p.tl)<<".."<<us(p.th)
    <<" tested="<<tested<<" pending="<<failed<<" sec="<<(double(clock())/CLOCKS_PER_SEC)<<" calls=";
  for(int i=1;i<=p.n;i++)cout<<calls[i]<<",";
  cout<<" hits=";for(int a=0;a<=p.widest;a++)cout<<hit[a]<<",";
  if(failed){cout<<" maxExp=";for(int i=0;i<p.N;i++)if(missing[i])cout<<i<<":"<<missing[i]<<",";}
  cout<<endl;
 }
};
struct Mask {uint64_t pass=0,fail=0;};
struct Candidate {
 Mass m;
 Template guide;
 double est;
 array<unique_ptr<Strategy>,24> strat;
 Candidate(int k,const I *u,I H,const Case&c,double J):m(k,u,H),guide(c){
   est=double(m.H(m)+m.Z)/Q-J;
 }
 Strategy& get(const Params &p,int k,int alt){
   REQUIRE(alt>=0&&alt<24);
   auto &t=strat[alt];if(t)return *t;
   // All choices here are search suggestions, rounded and verified in exact.hpp.
   double a=p.alpha[k],theta=0,threshold=1.38;
   if(alt==0)theta=.45;
   if(alt==1)theta=0;
   if(alt==2)theta=.45,a=min(.97,a+.045);
   if(alt==3)theta=1.,a=min(.97,a+.015);
   if(alt==4)theta=.25,a=max(.7,a-.05);
   if(alt==5)theta=.85,a=min(.986,a+.08),threshold=1.2;
   if(alt==6)theta=0,a=min(.982,a+.045);
   if(alt>=7){
     constexpr double choices[][3]{
        {.92,.90,2.2},{.86,.06,1.5},{.86,.45,2.2},{.92,.45,2.2},
        {.92,.18,2.0},{.86,.90,2.4},{.92,.06,1.5},{.94,.90,2.4},
        {.78,.06,1.5},{.92,1.60,2.2},{.86,.18,1.8},{.92,.45,1.8},
        {.97,.90,2.2},{.84,.90,3.0},{.86,.02,1.8},{.86,.90,2.2},
        {.95,.45,2.8}
     };
     a=choices[alt-7][0];theta=choices[alt-7][1];threshold=choices[alt-7][2];
   }
   auto x=guide;x.setup(a,theta,threshold);
   t=make_unique<Strategy>();x.transfer(*t);return *t;
 }
};
struct Point {
 Weights u{};I T=0,H=0,goal=0,mainroot=0;int lastExp=0;
 vector<S>old;vector<Candidate> nominees;
 vector<Mask> edge;
 // normalized square-root sum lower bound from sorted top masses and a cap.
 void init(const Params&p,Key z,int low){
   T=low?p.tl:p.th;
   for(int i=0;i<p.n;i++)u[i]=p.grid[z[i]];
   H=accumulate(u.begin(),u.end(),T);
   I v=0;
   for(int i=0;i<p.n;i++)v+=exact::root(exact::series_lower(u[i],H));
   mainroot=v;lastExp=z[p.n-1];
   if(p.ranked){
      ranked_goal(p);if(!edge.size())edge.resize(1<<p.n);return;
   }
   I r=p.tl/p.cap;
   if(p.xi){
     REQUIRE(p.xi>0&&p.xi<=1000);
     I l=1000/p.xi;
     REQUIRE(T%1000==0);
     I a=T/1000*p.xi;
     v+=l*exact::root(exact::series_lower(a,H))+exact::root(exact::series_lower(T-l*a,H));
   }else if(p.th<=(r+1)*p.cap){
     v+=r*exact::root(exact::series_lower(p.cap,H));
     v+=exact::root(exact::series_lower(T-r*p.cap,H));
   }else if(!r){
     v+=exact::root(exact::series_lower(T,H));
   }else{
     // Lower rank at the low end. The minimum square-root sum divided
     // by sqrt(total) is nondecreasing as total increases at fixed cap.
     I b=r*exact::root(exact::series_lower(p.cap,p.tl));
     b+=exact::root(exact::series_lower(p.tl-r*p.cap,p.tl));
     v+=exact::mul(b,exact::root(exact::series_lower(T,H)));
   }
   v=min(v,4*Q);goal=exact::fit((W(v)*v)>>(exact::q+4));
   if(!edge.size())edge.resize(1<<p.n);
 }
 void ranked_goal(const Params&p){
   // At z_n=e+1 use cap grid[e], at z_n=e use the more conservative grid[e-1].
   I W0=p.grid[max(0,lastExp-1)];
   I b=Q;
   if(p.tl>=W0){
     I r=p.tl/W0;
     b=r*exact::root(exact::series_lower(W0,p.tl));
     b+=exact::root(exact::series_lower(p.tl-r*W0,p.tl));
   }
   if(p.xi){
     int r=1000/p.xi;
     I c=r*exact::root(exact::series_lower(p.xi,1000));
     c+=exact::root(exact::series_lower(1000-p.xi*r,1000));
     b=max(b,c);
   }
   I v=min(4*Q,mainroot+exact::mul(b,exact::root(exact::series_lower(T,H))));
   I g=exact::fit((W(v)*v)>>(exact::q+4));
   if(g>goal){goal=g;for(auto &e:edge)e.fail=0;}
 }
 // Reset goals for a subcase where the largest suffix atom has mass <= xi*T/1000.
 void narrow(const Params&p){
   REQUIRE(p.xi>=1&&p.xi<=1000);
   if(p.ranked){ranked_goal(p);return;}
   int r=1000/p.xi;
   I a=T/1000*p.xi;
   REQUIRE(T%1000==0);
   I v=min(4*Q,mainroot+r*exact::root(exact::series_lower(a,H))+exact::root(exact::series_lower(T-r*a,H)));
   goal=exact::fit((W(v)*v)>>(exact::q+4));
   for(auto &e:edge)e={};
 }
 Candidate& prep(const Params&p,int k,Stats &st){
   REQUIRE(1<=k&&k<=p.n);
   if(nominees.capacity()<unsigned(p.n))nominees.reserve(p.n);
   while(int(nominees.size())<k){
     int l=int(nominees.size())+1; st.pts[l]++;
     VD m;for(int i=0;i<l;i++)m.push_back(double(u[i])/H);
     Case c;c.init(m);c.lift(old);double J=c.choose(p.steps,p.n<=2?8.:3.);old=c.R;
     nominees.emplace_back(l,u.data(),H,c,J);
   }
   return nominees[k-1];
 }
 bool test(const Params&p,Point &q,int k,int alt,int mask,Stats &st){
   if(!k)return goal>exact::logarithm.upper(Q/2)&&q.goal>exact::logarithm.upper(Q/2);
   REQUIRE(0<=mask&&mask<int(edge.size())&&0<=alt&&alt<=7);
   uint64_t bit=uint64_t(1)<<(alt*8+k-1);
   auto &e=edge[mask];if(e.pass&bit)return true;if(e.fail&bit)return false;
   auto &u=prep(p,k,st),&v=q.prep(p,k,st);
   bool okay=false;
   // Ignore very poor suggestions, which can only skip a successful proof.
   if((u.est<=double(goal)/Q+.006&&v.est<=double(q.goal)/Q+.006)){
     st.calls[k]++;
     auto &a=u.get(p,k,alt),&b=v.get(p,k,alt);
     auto z=pairbound(u.m,a,v.m,b);
     okay=z!=exact::BAD&&z<goal+q.goal;
   }
   if(okay)e.pass|=bit;else e.fail|=bit;
   return okay;
 }
};
// Shared chain check. A bit set in m denotes a lower endpoint. For each
// rounded cell the two extremes occur and every ordered pair is comparable.
template<class PointT>
bool all_pairs(const Params&p,Stats&st,vector<PointT>&v,const vector<pair<int,int>>&e,int k,int alt){
   for(auto [m,x]:e)if(!v[x].test(p,v[x],k,alt,0,st))return false;
   int full=(1<<p.n)-1;
   if(!v[e.front().second].test(p,v[e.back().second],k,alt,full,st))return false;
   for(auto [m,x]:e)for(auto [l,y]:e)
     if(l!=m && !(m&~l) && !v[x].test(p,v[y],k,alt,l^m,st))return false;
   return true;
}
template<class G> vector<pair<int,int>> corners(G&g,Key f){
  const auto &p=g.p;
  vector<pair<int,int>>e;
  for(int m=0;m<(1<<p.n);m++){
    Key r=f;
    for(int l=m&~1;l;l&=l-1)r[__builtin_ctz(l)]++;
    if(!is_sorted(r.begin(),r.begin()+p.n))continue;
    int id=p.idx(r,m&1);g.point(r,m&1);
    e.emplace_back(m,id);
  }
  REQUIRE(e.front().first==0&&e.back().first==(1<<p.n)-1);
  return e;
}
struct Grid {
 const Params&p; Stats st{};
 vector<Point>v;vector<Key>failed;
 Grid(const Params&x):p(x),v(2*x.choose[x.N+x.n-1][x.n-1]){}
 using E=pair<int,int>;
 Point &point(Key z,int low){
   int id=p.idx(z,low);REQUIRE(0<=id&&id<int(v.size()));
   auto &t=v[id];if(!t.H)t.init(p,z,low);
   REQUIRE(t.T==(low?p.tl:p.th));
   for(int i=0;i<p.n;i++)REQUIRE(t.u[i]==p.grid[z[i]]);
   return t;
 }
 void cell(Key f){
   st.tested++;auto e=corners(*this,f);
   for(int a=0;a<=p.widest;a++)for(int k=a?max(1,p.n-3):0;k<=p.n;k++){
     if(all_pairs(p,st,v,e,k,a)){st.hit[a]++;return;}
   }
   st.failed++;st.missing[f[p.n-1]]++;failed.push_back(f);
 }
 void run(Key f={},int i=1){
   if(i==p.n){
     if(p.first<=f[p.n-1]&&f[p.n-1]<=p.last)cell(f);
   }else for(int j=f[i-1];j<p.N;j++){f[i]=j;run(f,i+1);}
 }
};
