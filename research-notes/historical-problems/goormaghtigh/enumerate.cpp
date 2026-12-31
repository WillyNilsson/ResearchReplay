// Frobenius traces of R_m(X)=R_5(Y), m even.
// c++ -std=c++17 -O3 -march=native -fopenmp enumerate.cpp -o enumerate
// OMP_NUM_THREADS=2 ./enumerate 16 1202605 > traces16.csv
// Omit -fopenmp to run on a single thread. All arithmetic is integral.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>

using namespace std;

using vector24 = array<int,25>;
struct Power { int p, k, q; };

vector24 digits(int t,int p) {
    vector24 a{};
    for(int i=0;t;++i){a[i]=t%p;t/=p;}
    return a;
}

// The extension is F_p[T]/(T^k - sum c_i T^i).
// Exhaust all possible monic divisors of degrees 1 through floor(k/2).
bool irreducible(int p,int k,const vector24& c) {
    int bound=1;
    for(int d=1;2*d<=k;++d) {
        bound*=p;
        for(int index=0;index<bound;index++) {
            vector24 b=digits(index,p); b[d]=1;
            vector24 a=c; a[k]=-1;
            for(int j=k;j>=d;--j) {
                int s=a[j];
                if(s)for(int r=0;r<d;++r)a[j-d+r]=(a[j-d+r]-s*b[r])%p;
            }
            if(all_of(a.begin(),a.begin()+d,[](int v){return v==0;})) return false;
        }
    }
    return true;
}

int extension_trace(Power f,int m) {
    auto [p,k,q]=f;
    vector24 c{};
    for(int t=1;t<q;++t) {
        if(t%p==0)continue;
        c=digits(t,p);
        if(irreducible(p,k,c))break;
    }
    assert(irreducible(p,k,c));
    vector<unsigned char> a(q),b(q);
    for(int i=0;i<q;++i) {
        vector24 x=digits(i,p);
        vector24 v{};v[0]=1;
        for(int n=2;n<=m;++n) {
            // v <- 1 + x v. All terms are nonnegative.
            array<int64_t,49> u{};u[0]=1;
            for(int r=0;r<k;++r)if(x[r])
                for(int s=0;s<k;++s)u[r+s]+=int64_t(x[r])*v[s];
            for(int j=2*k-2;j>=k;--j) {
                int s=int(u[j]%p);
                if(s)for(int r=0;r<k;++r)u[j-k+r]+=int64_t(c[r])*s;
            }
            int label=0;
            for(int j=k-1;j>=0;--j){v[j]=int(u[j]%p);label=label*p+v[j];}
            if(n==5)++a[label];
            if(n==m)++b[label];
        }
    }
    int t=q;
    for(int i=0;i<q;i++)t-=a[i]*b[i];
    return t;
}

constexpr int lanes=16;
// Evaluate 1+...+x^(d-1) for every residue, in progressions of step lanes.
// The d-th forward differences vanish, including in small characteristic.
template<int d,bool collect>
inline int values(unsigned p, vector<unsigned char> &a) {
    alignas(64) uint32_t v[d][lanes];
    for(int j=0;j<lanes;j++) {
        unsigned w[d];
        for(int r=0;r<d;r++) {
            unsigned x=j+r*lanes;
            uint64_t z=1;
            for(int i=1;i<d;i++)z=(z*x+1)%p;
            w[r]=unsigned(z);
        }
        for(int r=0;r<d;r++) {
            v[r][j]=w[0];
            for(int i=0;i<d-1-r;i++)w[i]=(w[i+1]+p-w[i])%p;
        }
    }
    int total=0;
    for(unsigned base=0;base<p;base+=lanes) {
        for(unsigned j=0;j<lanes && base+j<p;++j) {
            if constexpr(collect)++a[v[0][j]];
            else total+=a[v[0][j]];
        }
        for(int r=1;r<d;r++) {
            for(int j=0;j<lanes;j++) {
                uint32_t s=v[r-1][j]+v[r][j];
                v[r-1][j]=s>=p?s-p:s;
            }
        }
    }
    return total;
}

int trace(Power f,int m) {
    int p=f.p;
    if(f.k>1)return extension_trace(f,m);
    vector<unsigned char> a(p);
    values<5,true>(p,a);
    switch(m) {
        case 14:return p-values<14,false>(p,a);
        case 16:return p-values<16,false>(p,a);
        case 18:return p-values<18,false>(p,a);
        case 20:return p-values<20,false>(p,a);
        case 22:return p-values<22,false>(p,a);
        default:abort();
    }
}

int main(int argc,char **argv) {
    if(argc!=3)return 1;
    int m=stoi(argv[1]),limit=stoi(argv[2]);
    assert(m>=14 && m<=22 && m%2==0 && limit>=2 && limit<(1<<25));
    vector<bool> seen(limit+1);
    vector<Power> queries;
    for(int p=2;p<=limit;++p)if(!seen[p]) {
        for(int j=p;j<=limit;j+=p)seen[j]=true;
        int k=1;
        for(int64_t q=p;q<=limit;q*=p,++k)queries.push_back({p,k,(int)q});
    }
    sort(queries.begin(),queries.end(),[](auto a,auto b){return a.q<b.q;});
    cout<<"p,k,q,trace\n";
    for(int i=0;i<int(queries.size());i+=1024) {
        int n=min(1024,int(queries.size())-i);
        vector<int> out(n);
        #pragma omp parallel for schedule(dynamic,4)
        for(int j=0;j<n;++j)out[j]=trace(queries[i+j],m);
        for(int j=0;j<n;++j) {
            auto [p,k,q]=queries[i+j];
            int64_t t=out[j],degree=3*(m-2);
            assert(t*t<=q*degree*degree);
            cout<<p<<','<<k<<','<<q<<','<<t<<'\n';
        }
        cout.flush();
    }
}
