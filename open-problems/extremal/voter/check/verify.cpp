#include "local.hpp"
static int remaining=0;
void leftovers(const Params&p,const Cells&v,int xe=0,int xf=0){
  int covered=0;
  for(auto f:v){
    if(xf>0&&rescue(p,f,xf)){covered++;continue;}
    ++remaining;
    cout<<"unresolved x="<<xe<<","<<xf<<" e=";
    for(int i=1;i<p.n;i++)cout<<int(f[i])<<",";
    cout<<endl;
  }
  if(covered)cout<<"local x<="<<xf<<" passed="<<covered<<endl;
}
void split(const Params&p,const Cells&v,int xe,int xf,int depth=0){
  if(v.empty())return;
  Cells todo;
  int common=xf==1000?xe:0;
  if(xe>=500&&xf<=600)common=480;
  if(xe>=600&&xf<=850)common=(2*xe+xf)/3;
  if(depth&&xf<=500)common=min(480,(xe+xf)/2);
  if(depth==2&&xe>=475&&xf<=600)common=490;
  {
   SplitGrid g(p,xe,xf,common);
   for(auto f:v)g.cell(f);
   cout<<"x="<<xe<<".."<<xf<<" d="<<depth<<" only k="<<p.n+1<<" calls="<<g.st.calls[p.n+1]<<" ";g.st.report(p);
   todo=move(g.failed);
  }
  if(todo.empty())return;
  if(depth>=2||xf==xe+1){
   for(int pick:{480,455}){
      if(todo.empty()||pick==common||xe<375||xf>625)continue;
      SplitGrid g(p,xe,xf,pick);
      for(auto f:todo)g.cell(f);
      cout<<"fixed "<<pick<<" x="<<xe<<".."<<xf<<" left="<<g.failed.size()<<"/"<<todo.size()<<endl;
      todo=move(g.failed);
   }
   todo=relative(p,todo,xe,xf);
   leftovers(p,todo,xe,xf);
   return;
  }
  int mid=(xe+xf)/2;
  split(p,todo,xe,mid,depth+1);
  split(p,todo,mid,xf,depth+1);
}
vector<Obligation> initial(Params&p){
 Grid g(p);g.run();g.st.report(p);
 REQUIRE(g.st.tested==p.choose[p.N+p.n-2][p.n-1]);
 vector<Obligation> o;slabs(p,g);
 if(g.failed.empty())return o;
 if(!p.tl){leftovers(p,g.failed);return o;}
 int prev=1000;
 for(int xi:{850,750,600,500,400,334,250,200,125,83,50,25}){
  if(g.failed.empty())break;
  map<int,Cells> buckets;
  for(auto f:g.failed){
   I cap=min(p.cap,p.grid[f[p.n-1]]);
   int upper=min<I>(prev,(1000*cap+p.tl-1)/p.tl);
   if(xi<upper)buckets[upper].push_back(f);
  }
  for(auto&[xf,v]:buckets)o.push_back({xi,xf,move(v)});
  p.xi=xi;
  for(auto&t:g.v)if(t.H)t.narrow(p);
  auto todo=move(g.failed);g.failed.clear();g.st={};
  for(auto f:todo)g.cell(f);
  cout<<"Xi="<<xi<<" ";g.st.report(p);
  prev=xi;
 }
 if(!g.failed.empty())leftovers(p,g.failed,0,prev);
 p.xi=0;
 return o;
}
int main(int argc,char**argv){
 REQUIRE(argc==7);
 Params p;
 p.setup(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]),atoi(argv[6]));
 REQUIRE(p.n<=7);
 p.ranked=p.n==7; p.steps=24;
 auto o=initial(p);
 for(const auto& item:o)
   split(p,item.cells,item.xe,item.xf);
 cout<<"UNRESOLVED="<<remaining<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<endl;
 return remaining?1:0;
}
