#pragma once
#include "grid.hpp"

// Conditional extension by one additional atom. On an interval
// xe/1000 <= u_{n+1}/T <= xf/1000, the same quantile used in the chain can
// round this ratio to its endpoints while preserving E[u_{n+1}]. The two
// masses at each old vertex are ordered from larger to smaller ratio.
struct SplitPoint {
  Weights base{};
  I H=0,T=0,goal[2]{};
  Mass m[2];
  vector<Mask>edge;
  unique_ptr<Candidate> guide[2];
  int x[2]{};
  bool shared=false; int pick=0;
  void init(const Params&p,Key z,int low,int xe,int xf,int common){
    REQUIRE(p.n<8&&p.tl>0&&1<=xe&&xe<xf&&xf<=1000);
    shared=(common>0);pick=common;x[0]=xf;x[1]=xe;
    T=low?p.tl:p.th;
    REQUIRE(T%1000==0);
    for(int i=0;i<p.n;i++)base[i]=p.grid[z[i]];
    if(p.relativeHi){
      int a=low?p.relativeLo:p.relativeHi;
      REQUIRE(0<a&&a<=600);
      T=base[p.n-1]*a*1000;
      for(auto&u:base)u*=100000;
    }
    H=accumulate(base.begin(),base.end(),T);
    I b=0;
    for(int i=0;i<p.n;i++)b+=exact::root(exact::series_lower(base[i],H));
    for(int j=0;j<2;j++){
      Weights u=base;
      I a=T/1000*x[j];u[p.n]=a;
      m[j]=Mass(p.n+1,u.data(),H);
      // r copies of the cap plus a remainder give a lower bound even
      // when the remainder is larger than the cap.
      int r=1000/xf;REQUIRE(r*a<=T);
      I v=b+r*exact::root(exact::series_lower(a,H))+exact::root(exact::series_lower(T-r*a,H));
      v=min(v,4*Q);goal[j]=exact::fit((W(v)*v)>>(exact::q+4));
    }
    edge.resize(1<<p.n);
  }
  Strategy &get(const Params&p,int j,int alt,Stats&st){
    int k=p.n+1;
    if(shared)j=1;
    if(!guide[j]){
      Weights u=base;int ratio=shared?pick:x[j];
      if(!shared&&ratio==500)ratio=480;
      u[p.n]=T/1000*ratio;
      VD a;vector<S>old;
      for(int l=1;l<=k;l++){
        a.push_back(double(u[l-1])/H);
        Case c;c.init(a);c.lift(old);double J=c.choose(p.steps);
        if(l==k)guide[j]=make_unique<Candidate>(k,u.data(),H,c,J);
        old=move(c.R);
      }
      st.pts[k]++;
    }
    return guide[j]->get(p,k,alt);
  }
  bool test(const Params&p,SplitPoint &q,int k,int alt,int mask,Stats&st){
    REQUIRE(k==p.n+1&&0<=mask&&mask<int(edge.size())&&0<=alt&&alt<24);
    uint64_t bit=uint64_t(1)<<alt;
    auto &e=edge[mask];if(e.pass&bit)return true;if(e.fail&bit)return false;
    for(int i=0;i<2;i++)for(int j=i;j<2;j++){
      auto &u=get(p,i,alt,st),&w=q.get(p,j,alt,st);
      st.calls[k]++;
      auto a=pairbound(m[i],u,q.m[j],w);
      if(a==exact::BAD||a>=goal[i]+q.goal[j]){
        e.fail|=bit;return false;
      }
    }
    e.pass|=bit;return true;
  }
};
struct SplitGrid {
 const Params&p; Stats st{};
 int low,high,shared;
 vector<SplitPoint>v;vector<Key>failed;
 SplitGrid(const Params&x,int xe,int xf,int common)
 :p(x),low(xe),high(xf),shared(common),v(2*x.choose[x.N+x.n-1][x.n-1]){}
 SplitPoint &point(Key z,int lo){
   int id=p.idx(z,lo);REQUIRE(0<=id&&id<int(v.size()));
   auto&t=v[id];if(!t.H)t.init(p,z,lo,low,high,shared);
   if(p.relativeHi){
    REQUIRE(t.T==p.grid[z[p.n-1]]*(lo?p.relativeLo:p.relativeHi)*1000);
   }else REQUIRE(t.T==(lo?p.tl:p.th));
   for(int i=0;i<p.n;i++)REQUIRE(t.base[i]==p.grid[z[i]]*(p.relativeHi?100000:1));
   return t;
 }
 void cell(Key f){
   st.tested++;auto e=corners(*this,f);
   for(int a:{0,2,4,3,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23})if(all_pairs(p,st,v,e,p.n+1,a)){
     st.hit[a]++;return;
   }
   st.failed++;st.missing[f[p.n-1]]++;failed.push_back(f);
 }
};
