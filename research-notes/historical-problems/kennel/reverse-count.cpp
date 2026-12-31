// H. E. Dudeney, Amusements in Mathematics (1917), puzzle 344.
// Independent reverse count of all 46-move solutions, without the row and
// column bound in count.cpp. Standard C++17, no external dependencies.
#include <array>
#include <cstddef>
#include <iostream>
#include <map>
#include <unordered_map>
#include <limits>
#include <cstdint>
#include <vector>
#include <cstdlib>

// Positions are in reading order, numbered 0,...,24. Position of dog i+1
// is x[i]. An unordered_map compares all entries, even if a hash collides.
using State = std::array<unsigned char,20>;
struct Hash {
    std::size_t operator()(const State& x) const {
        std::size_t v=0;
        for (auto p : x) v=131*v+p;
        return v;
    }
};
using Ways = std::array<std::uint64_t,3>;
using Layer = std::unordered_map<State,Ways,Hash>;
// Columns are for alternative target, Dudeney target, all other targets.
using OneBased = std::array<int,20>;
const OneBased A = {1,12,19,10,3,6,17,8,5,14,7,16,13,4,15,18,11,2,9,20};
const OneBased B = {1,12,19,8,5,14,17,6,3,10,13,16,7,4,15,18,11,2,9,20};
void accumulate(Ways& a, const Ways& b) {
    // Saturation tracks min(actual value,cap) under addition. All reported
    // final results are strictly below cap, hence exact.
    constexpr std::uint64_t cap=std::numeric_limits<std::uint64_t>::max();
    for(int i=0;i<3;i++) a[i]=(a[i]>cap-b[i])?cap:a[i]+b[i];
}
std::vector<int> adj[25];
int cost[20][25];
std::map<int,int> targets;
constexpr int limit=46;

int distance(const State& x) {
    int h=0;
    for (int i=0; i<20; ++i) h+=cost[i][x[i]];
    return h;
}
void generate(State x, int length, int mask, Layer& terminal) {
    if (length==20) {
        int h=distance(x);
        ++targets[h];
        if(h<=limit) {
            OneBased z;
            for(int i=0;i<20;i++)z[i]=x[i]+1;
            terminal[x][z==A ? 0 : z==B ? 1 : 2]=1;
        }
        return;
    }
    for (int p=0; p<20; ++p) {
        if(mask & (1<<p)) continue;
        if(length) {
            int last=x[length-1], dr=p/5-last/5, dc=p%5-last%5;
            if(dr*dr+dc*dc!=5) continue;
        }
        x[length]=p;
        generate(x,length+1,mask | (1<<p),terminal);
    }
}
int main() {
    for(int p=0;p<25;++p) for(int q=0;q<25;++q) {
        int d=std::abs(p/5-q/5)+std::abs(p%5-q%5);
        if(d==1) adj[p].push_back(q);
        if(p<20) cost[p][q]=d;
    }
    Layer prev,now;
    generate(State{},0,0,now);
    int count=0;
    for (auto [h,n] : targets) {std::cout << "H "<<h<<" "<<n<<"\n"; count+=n;}
    std::cout << "targets " << count << std::endl;
    unsigned long long total=0;
    for(int t=0;t<=limit;++t) {
        total+=now.size();
        std::cout << "depth "<<t<<" "<<now.size()<<std::endl;
        if(now.empty()) break;
        Layer next;
        next.reserve(now.size()+now.size()/8);
        for(const auto& item : now) {
            State x=item.first;
            int h=distance(x), used=0;
            if(now.size()==1) {
                std::cout << "state";
                for(int p : x) std::cout << " " << p+1;
                std::cout << " H=" << h << std::endl;
            }
            if(h==0) {
                if(t<limit) {std::cerr<<"A shorter solution exists\n";return 1;}
                for(auto n:item.second)std::cout << "paths " << n << std::endl;
                continue;
            }
            for(int p:x) used |= (1<<p);
            for(int i=0;i<20;i++) {
                int p=x[i];
                for(int q:adj[p]) if(!(used & (1<<q))) {
                    if(t+1+h-cost[i][p]+cost[i][q]>limit) continue;
                    x[i]=q;
                    if(!prev.count(x)) accumulate(next[x],item.second);
                    x[i]=p;
                }
            }
        }
        prev.swap(now);
        now.swap(next);
    }
    std::cout<<"states "<<total<<"\n";
}
