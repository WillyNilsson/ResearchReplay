// Independent check of H. E. Dudeney, Amusements in Mathematics, 344.
// Compile with a C++17 compiler. No external dependencies.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <limits>
#include <unordered_map>
#include <utility>
#include <vector>

using Cell = unsigned char;
// Entry i is the square of dog i+1. Cell numbers are zero based, row by row.
using Position = std::array<Cell, 20>;
std::array<std::vector<Cell>,25> walk;
std::array<std::vector<Cell>,20> leap;
Position start;
std::vector<std::pair<int,Position>> targets;

int taxicab(Cell a, Cell b) {
    return std::abs(a/5 - b/5) + std::abs(a%5 - b%5);
}
int bound(const Position& a, const Position& b) {
    int sum=0;
    for (int dog=0; dog<20; ++dog)
        sum += taxicab(a[dog],b[dog]);
    return sum;
}
void tours(Position& p, int used, int length) {
    if (length==20) {
        targets.emplace_back(bound(start,p),p);
        return;
    }
    for (int next : leap[p[length-1]]) {
        if (used & (1<<next)) continue;
        p[length]=next;
        tours(p, used|(1<<next), length+1);
    }
}
struct Hash {
    std::size_t operator()(const Position& p) const noexcept {
        std::uint64_t h=0;
        for (auto v:p) h = h*131 + v;
        return h;
    }
};
// Membership compares the full positions, even if their hashes agree.
using Count = std::uint64_t;
constexpr Count cap = std::numeric_limits<Count>::max();
Count add(Count a, Count b) {
    return a > cap-b ? cap : a+b;
}
Count multiply(Count a, Count b) {
    return b && a > cap/b ? cap : a*b;
}
using Layer = std::unordered_map<Position,Count,Hash>;
Layer half(const Position& first, const Position& last, int budget) {
    Layer a={{first,1}};
    for (int moves=1; moves<=budget/2; ++moves) {
        Layer b;
        for (const auto& entry:a) {
            Position p=entry.first;
            unsigned occupied=0;
            for (Cell v:p) occupied |= 1u<<v;
            int h = bound(p,last);
            for (int dog=0; dog<20; ++dog) {
                Cell u=p[dog];
                for (Cell v:walk[u]) {
                    if (occupied & (1u<<v)) continue;
                    if (moves+h-taxicab(u,last[dog])+taxicab(v,last[dog]) > budget) continue;
                    p[dog]=v;
                    Count& value=b[p];
                    value=add(value,entry.second);
                    p[dog]=u;
                }
            }
        }
        a.swap(b);
    }
    return a;
}
int main() {
    std::iota(start.begin(),start.end(),0);
    for (int i=0; i<25; ++i) for (int j=0; j<25; ++j) {
        if (taxicab(i,j)==1) walk[i].push_back(j);
        int x=i%5-j%5,y=i/5-j/5;
        if (i<20 && j<20 && x*x+y*y==5) leap[i].push_back(j);
    }
    for (int i=0; i<20; ++i) {
        Position p={};
        p[0]=i;
        tours(p,1<<i,1);
    }
    std::sort(targets.begin(),targets.end());
    std::cout << "tours: " << targets.size() << std::endl;
    for (int budget : {44,46}) {
        int tested=0;
        Count total=0;
        std::cout << "moves=" << budget << std::endl;
        std::cout << "target H forward backward common plays" << std::endl;
        for (const auto& [h,goal]:targets) {
            if (h>budget) break;
            Layer forward=half(start,goal,budget);
            Layer backward=half(goal,start,budget);
            std::size_t common=0;
            Count paths=0;
            for (const auto& [mid,n]:forward) {
                auto p=backward.find(mid);
                if (p==backward.end()) continue;
                ++common;
                paths=add(paths,multiply(n,p->second));
            }
            total=add(total,paths);
            std::cout << ++tested << ' ' << h << ' ' << forward.size()
                      << ' ' << backward.size() << ' ' << common << ' ' << paths
                      << std::endl;
            if (common>0) {
                std::cout << "cells";
                for (auto v:goal) std::cout << ' ' << int(v+1);
                std::cout << std::endl;
            }
        }
        if (total==cap) throw std::overflow_error("count reached cap");
        std::cout << "total=" << total << std::endl;
    }
}
