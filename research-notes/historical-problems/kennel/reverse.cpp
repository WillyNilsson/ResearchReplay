// H. E. Dudeney, Amusements in Mathematics (1917), puzzle 344.
// A direct reverse breadth-first proof that no knight's string is reachable
// in at most 44 doorway moves. Standard C++17, no external dependencies.
#include <array>
#include <cstddef>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
#include <cstdlib>

// Positions are in reading order, numbered 0,...,24. Position of dog i+1
// is x[i]. An unordered_set compares all entries, even if a hash collides.
using State = std::array<unsigned char,20>;
struct Hash {
    std::size_t operator()(const State& x) const {
        std::size_t v=0;
        for (auto p : x) v=131*v+p;
        return v;
    }
};
using Layer = std::unordered_set<State,Hash>;
std::vector<int> adj[25];
int cost[20][25];
std::map<int,int> targets;
constexpr int limit=44;

int distance(const State& x) {
    int h=0;
    for (int i=0; i<20; ++i) h+=cost[i][x[i]];
    return h;
}
void generate(State x, int length, int mask, Layer& terminal) {
    if (length==20) {
        int h=distance(x);
        ++targets[h];
        if(h<=limit) terminal.insert(x);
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
        for(State x : now) {
            int h=distance(x), used=0;
            if(now.size()==1) {
                std::cout << "state";
                for(int p : x) std::cout << " " << p+1;
                std::cout << " H=" << h << std::endl;
            }
            if(h==0) {std::cerr<<"A shorter solution exists\n";return 1;}
            for(int p:x) used |= (1<<p);
            for(int i=0;i<20;i++) {
                int p=x[i];
                for(int q:adj[p]) if(!(used & (1<<q))) {
                    if(t+1+h-cost[i][p]+cost[i][q]>limit) continue;
                    x[i]=q;
                    if(!prev.count(x)) next.insert(x);
                    x[i]=p;
                }
            }
        }
        prev.swap(now);
        now.swap(next);
    }
    std::cout<<"states "<<total<<"\nNo solution in at most "<<limit<<" moves.\n";
}
