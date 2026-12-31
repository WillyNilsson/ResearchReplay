// Dudeney 344. All optimal targets and numbers of exact single-dog move lists.
// This second program explores forward and uses one extra lower bound based
// on forced exits from rows or columns. g++ -O3 -std=c++17 count.cpp -o count
#include <iostream>
#include <cassert>
#include <array>
#include <algorithm>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>

namespace {
using namespace std;
using Key = unsigned __int128; // 25 fields of five bits
using Count = unsigned __int128;
struct Hash {
    size_t operator()(Key x) const {
        uint64_t v=uint64_t(x) ^ uint64_t(x>>64)*0x9e3779b97f4a7c15ULL;
        v^=v>>30;v*=0xbf58476d1ce4e5b9ULL;
        v^=v>>27;v*=0x94d049bb133111ebULL;
        return v^(v>>31);
    }
};
using Layer = unordered_map<Key,Count,Hash>;

void add(Count& d,Count c){
    if(d+c<d) throw overflow_error("count overflow");
    d+=c;
}
string decimal(Count c){
    if(c<10) return string(1,'0'+c);
    return decimal(c/10)+decimal(c%10);
}
using Target = array<int,20>;       // target cell of dog i+1
int D[25][25],cost[25][21];
vector<int> adjacent[25];
vector<pair<int,Target>> targets;
int LISdef[32768];
constexpr int limit = 46;

void generate(Target x, int length, int mask, int h){
    if(length==20){targets.emplace_back(h,x);return;}
    for(int q=0;q<20;++q){
        if(mask&(1<<q))continue;
        if(length){int p=x[length-1];if(p/5==q/5 || p%5==q%5 || D[p][q]!=3)continue;}
        x[length]=q;
        generate(x,length+1,mask|(1<<q),h+D[length][q]);
    }
}
void prepare(){
    for(int p=0;p<25;p++)for(int q=0;q<25;q++){
        D[p][q]=abs(p/5-q/5)+abs(p%5-q%5);
        if(D[p][q]==1)adjacent[p].push_back(q);
    }
    // Encode lists of up to five entries in {1,...,5} as base-eight digits.
    for(int code=1;code<32768;code++){
        int a[5],n=0,L=0;
        for(int t=code;t;t>>=3)a[n++]=t&7;
        reverse(a,a+n);
        int best[5]={};
        for(int i=0;i<n;++i){
            best[i]=1;
            for(int j=0;j<i;++j)if(a[j]<a[i]) best[i]=max(best[i],best[j]+1);
            L=max(L,best[i]);
        }
        LISdef[code]=n-L;
    }
    generate(Target{},0,0,0);
    sort(targets.begin(),targets.end());
}
int extra(Key key, const Target& goal) {
    int rows[5]={},cols[5]={};
    for(int p=0;p<25;p++,key>>=5){
        int dog=int(key&31);
        if(!dog)continue;
        int q=goal[dog-1];
        if(p/5==q/5)rows[p/5]=8*rows[p/5]+1+q%5;
        if(p%5==q%5)cols[p%5]=8*cols[p%5]+1+q/5;
    }
    int e=0;
    for(int i=0;i<5;i++)e+=LISdef[rows[i]]+LISdef[cols[i]];
    return 2*e;
}
Count compute(const Target& goal, int index, int h0){
    Key start=0,end=0;
    for(int i=0;i<20;i++){
        start |= Key(i+1)<<(5*i);
        end |= Key(i+1)<<(5*goal[i]);
        for(int p=0;p<25;p++)cost[p][i+1]=D[p][goal[i]];
    }
    Layer prev,now;
    now.emplace(start,1);
    size_t total=0;
    int t=0;
    for(;t<limit&&!now.empty();t++){
        total+=now.size();
        if(now.count(end))throw runtime_error("distance is smaller than anticipated");
        Layer next;
        for(auto [key,multiplicity]:now){
            int vacant=0,h=0;
            for(int p=0;p<25;p++){
                int dog=int(key>>(5*p)&31);
                if(dog==0)vacant |= 1<<p;
                else h+=cost[p][dog];
            }
            if(t+h+extra(key,goal)>limit)continue;
            for(int mask=vacant;mask;mask&=mask-1){
                int q=__builtin_ctz(mask);
                for(int p:adjacent[q]){
                    int dog=int(key>>(5*p)&31);
                    if(!dog||t+1+h+cost[q][dog]-cost[p][dog]>limit)continue;
                    Key y=key^(Key(dog)<<(5*p))^(Key(dog)<<(5*q));
                    if(!prev.count(y))add(next[y],multiplicity);
                }
            }
        }
        prev.swap(now);
        now.swap(next);
    }
    total+=now.size();
    Count n=now.count(end)?now.at(end):0;
    cout<<"target "<<index<<" h="<<h0<<" states="<<total<<" paths="<<decimal(n)<<endl;
    if(n){
        for(int i=0;i<20;i++)cout<<(i?" ":"")<<goal[i]+1;
        cout<<endl;
    }
    return n;
}
}
int main(){
    prepare();
    Count sum=0;int index=0,reachable=0;
    cout<<"targets "<<targets.size()<<endl;
    for(const auto &[h,x]:targets)if(h<=limit){
        Count n=compute(x,++index,h);
        add(sum,n);
        if(n)reachable++;
    }
    cout<<"reachable "<<reachable<<" total "<<decimal(sum)<<endl;
}
