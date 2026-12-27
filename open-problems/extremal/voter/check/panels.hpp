#pragma once
#include "split.hpp"
using Cells=vector<Key>;
struct Obligation {
 int xe,xf;
 Cells cells;
};
// Secondary test for ranked cells where T has size above a multiple
// r of the largest allowed next atom. Use r copies of u_n as the cap.
void slabs(const Params&p,Grid&g){
 if(!p.ranked||!p.tl||g.failed.empty())return;
 vector<Cells> rows(p.N);
 Cells v;
 for(auto f:g.failed){
  if(p.tl>=p.grid[f[p.n-1]])rows[f[p.n-1]].push_back(f);
  else v.push_back(f);
 }
 g.failed.clear();g.st={};
 vector<I> saved(g.v.size(),-1);
 for(int j=0;j<p.N;j++)if(!rows[j].empty()){
  int r=p.tl/p.grid[j];
  for(auto f:rows[j])for(auto [m,id]:corners(g,f))if(saved[id]<0){
   auto&t=g.v[id];
   saved[id]=t.goal;
   I a=t.u[p.n-1];
   REQUIRE(r*a<=t.T);
   I b=t.mainroot+r*exact::root(exact::series_lower(a,t.H))+
      exact::root(exact::series_lower(t.T-r*a,t.H));
   b=min(b,4*Q);
   t.goal=exact::fit((W(b)*b)>>(exact::q+4));
   for(auto&e:t.edge)e={};
  }
  for(auto f:rows[j])g.cell(f);
  for(unsigned i=0;i<saved.size();i++)if(saved[i]>=0){
   auto&t=g.v[i];
   t.goal=saved[i]; saved[i]=-1;
   for(auto&e:t.edge)e={};
  }
 }
 if(g.st.tested){cout<<"rank slab ";g.st.report(p);}
 g.failed.insert(g.failed.end(),v.begin(),v.end());
}
