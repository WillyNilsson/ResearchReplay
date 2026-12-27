#pragma once
#include "relative.hpp"
struct Box {
  Weights lo{},hi{};
  // Coordinate 0 stores T; u_1=1 is never subdivided.
  Box(const Params&p,Key f){
    lo[0]=p.tl;hi[0]=p.th;
    for(int i=1;i<p.n;i++){lo[i]=p.grid[f[i]+1];hi[i]=p.grid[f[i]];}
  }
  vector<Box> children(int n,int i)const{
    int l=i,r=i;
    if(i>0){
     while(l>1&&lo[l-1]==lo[i]&&hi[l-1]==hi[i])l--;
     while(r+1<n&&lo[r+1]==lo[i]&&hi[r+1]==hi[i])r++;
    }
    I m=(lo[i]+hi[i])/2;
    if(i==0)m=m/1000*1000;
    REQUIRE(lo[i]<m&&m<hi[i]);
    vector<Box> out;
    for(int j=l;j<=r+1;j++){
      auto t=*this;
      for(int k=l;k<=r;k++)if(k<j)t.lo[k]=m;else t.hi[k]=m;
      out.push_back(t);
    }
    return out;
  }
  void set(Params&p,int xf)const{
    p.ranked=false;p.relativeLo=p.relativeHi=0;p.tl=lo[0];p.th=hi[0];
    p.xi=xf;
    for(int i=1;i<p.n;i++){p.grid[2*i]=hi[i];p.grid[2*i+1]=lo[i];}
  }
  bool okay(int n,int m,Key&z)const{
    I w=UNIT;
    for(int i=1;i<n;i++){
      bool low=(m>>i)&1;
      I a=low?lo[i]:hi[i];
      if(a>w)return false;
      w=a;z[i]=2*i+low;
    }
    return true;
  }
  bool basic(Params p,int xf)const{
    set(p,xf);
    vector<Point>v;Stats st;
    vector<pair<int,int>>e;
    for(int m=0;m<(1<<p.n);m++){
      Key z={};if(!okay(p.n,m,z))continue;
      e.push_back({m,int(v.size())});
      v.emplace_back();v.back().init(p,z,m&1);
    }
    REQUIRE(e.front().first==0&&e.back().first==(1<<p.n)-1);
    for(int a:{0,2,4,5,6,3,1,7})for(int k=a?max(1,p.n-3):0;k<=p.n;k++)
      if(all_pairs(p,st,v,e,k,a))return true;
    return false;
  }
};
inline bool rescue(const Params&p,Key f,int xf){
  Box b(p,f);
  if(b.basic(p,xf))return true;
  for(int j:{3,4,0,2,5,1,6})if(j<p.n){
    bool good=true;
    for(const auto&c:b.children(p.n,j)){
      if(!c.basic(p,xf)){good=false;break;}
    }
    if(good)return true;
  }
  return false;
}
