#pragma once
#include "panels.hpp"
// Within one e_n panel let a=T/u_n and x=u_{n+1}/T. Round u_2..u_n,
// then a preserving E[T], then x preserving E[u_{n+1}].
Cells relative(const Params&p0,const Cells&v,int xe,int xf){
 if(v.empty()||xe<300||p0.n!=7)return v;
 Cells left;
 vector<Cells> batch(p0.N);
 for(auto f:v)batch[f[6]].push_back(f);
 for(int e=0;e<p0.N;e++)if(!batch[e].empty()){
  Params p=p0;
  p.relativeLo=100*p.tl/p.grid[e];
  p.relativeHi=min((100000+xe-1)/xe,int((100*p.th-1)/p.grid[e+1]+1));
  if(!p.relativeLo){
    left.insert(left.end(),batch[e].begin(),batch[e].end());continue;
  }
  REQUIRE(p.relativeLo<=p.relativeHi);
  p.alpha[8]=.90;
  int guide=(xf>=500&&xe<=600)?490:min(830,(xe+xf)/2);
  SplitGrid g(p,xe,xf,guide);
  for(auto f:batch[e])g.cell(f);
  cout<<"relative e="<<e<<" a="<<p.relativeLo<<".."<<p.relativeHi<<" x="<<xe<<".."<<xf<<" left="<<g.failed.size()<<"/"<<batch[e].size()<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
  left.insert(left.end(),g.failed.begin(),g.failed.end());
 }
 return left;
}
