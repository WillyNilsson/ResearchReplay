// Independent validation of affine curve counts. Read only the two supplied CSVs.
// c++ -std=c++17 -O3 -fopenmp recount.cpp -o recount
// OMP_NUM_THREADS=2 ./recount path/to/Formula
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include <chrono>
using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
using u128 = unsigned __int128;
using Sum = array<int,18>;
constexpr int maxQ = 500000;
using Coefs = array<int,19>;
struct Row{int p,k,q; Coefs dims{}; Sum traces{};};
using Histogram = vector<unsigned char>;
// Encode polynomials in base p starting from lowest degree.
Coefs decode(int i,int p){
    Coefs a{};
    for(int n=0;i>0;n++){
        assert(n<19); a[n]=i%p; i/=p;
    }
    return a;
}
int ipow(int p,int k){int a=1;while(k-->0)a*=p;return a;}
void checkField(const Row& r){
    int p=r.p,k=r.k;
    if(k==1)return;
    for(int i=0;i<k;i++)assert(0<=r.dims[i]&&r.dims[i]<p);
    // Prove irreducibility by ruling out all monic divisors through half degree.
    for(int d=1;2*d<=k;d++){
        int bound=ipow(p,d);
        for(int idx=0;idx<bound;idx++){
            auto b=decode(idx,p); b[d]=1;
            Coefs a=r.dims; a[k]=-1; // negative defining polynomial
            for(int j=k;j>=d;j--){
                int t=a[j];
                for(int l=0;l<=d;l++)a[j-d+l]=(a[j-d+l]-t*b[l])%p;
            }
            bool nonzero=false;
            for(int i=0;i<d;i++)if(a[i]!=0)nonzero=true;
            assert(nonzero);
        }
    }
}
struct Fq {
    int p,k,q;
    u64 ceilInv;
    Coefs dims;
    explicit Fq(const Row& r): p(r.p),k(r.k),q(r.q),ceilInv(~u64(0)/r.p+1),dims(r.dims){}
    inline int primeNext(u64 a,u64 b)const{
        u64 v=a*b+1;
        // v < p^2 and p^3 < 2^64. Quotient error < 1/p, rounding down exact.
        return int(v - u64((u128(v)*ceilInv)>>64)*p);
    }
    int extNext(int a,int b)const{
        auto x=decode(a,p),y=decode(b,p);
        array<int,39> r{};r[0]=1;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++)r[i+j]+=x[i]*y[j];
        for(int l=2*k-2;l>=k;l--){
            int c=r[l]%p;
            for(int i=0;i<k;i++)r[l-k+i]+=c*dims[i];
        }
        int val=0;
        for(int i=k-1;i>=0;i--)val=val*p+r[i]%p;
        assert(0<=val&&val<q); return val;
    }
    template<bool prime>
    inline int step(int x, int s)const{
        if constexpr(prime)return primeNext(x,s);
        return extNext(x,s);
    }
    template<bool prime>
    Sum compute()const{
        Histogram H4(q,0),H5(q,0),H6(q,0);
        vector<int> tail(q);
        for(int x=0;x<q;x++){
            int t=1;
            for(int i=2;i<=4;i++)t=step<prime>(x,t);
            H4[t]++;
            t=step<prime>(x,t); H5[t]++;
            t=step<prime>(x,t); H6[t]++;
            tail[x]=t;
        }
        Sum s{};
        for(int x=0;x<q;x++){
            int t=step<prime>(x,tail[x]);
            t=step<prime>(x,t); s[0]+=H4[t];s[7]+=H5[t];s[15]+=H6[t]; // 8
            t=step<prime>(x,t); s[1]+=H4[t];s[16]+=H6[t];
            t=step<prime>(x,t); s[8]+=H5[t];s[17]+=H6[t]; // 10
            t=step<prime>(x,t); s[2]+=H4[t];
            t=step<prime>(x,t); s[3]+=H4[t];s[9]+=H5[t]; // 12
            t=step<prime>(x,t);
            t=step<prime>(x,t); s[4]+=H4[t];s[10]+=H5[t]; // 14
            t=step<prime>(x,t); s[5]+=H4[t];
            t=step<prime>(x,t); s[11]+=H5[t]; // 16
            s[6]+=H4[step<prime>(x,t)];
            for(int col=12;col<=14;col++){
                t=step<prime>(x,t);t=step<prime>(x,t);s[col]+=H5[t];
            }
        }
        for(auto& t : s)t=q-t;
        return s;
    }
};
static std::istringstream parser(string line){
    replace(line.begin(),line.end(),',',' ');
    return istringstream(line);
}
int main(int argc,char** argv){
    assert(argc>=2);
    string dir=argv[1],line;
    map<int,Row> rows;
    vector<bool> seen(maxQ+1);
    for(int p=2;p<=maxQ;p++)if(!seen[p]){
        for(int j=p;j<=maxQ;j+=p)seen[j]=true;
        int k=1;
        for(i64 t=p;t<=maxQ;t*=p,k++)rows.emplace(int(t),Row{p,k,int(t)});
    }
    ifstream fields(dir+"/fields.csv");assert(getline(fields,line));
    while(getline(fields,line)){
        int p,k,q;auto f=parser(line);assert(f>>p>>k>>q);
        auto& r=rows.at(q);assert(k>1&&p==r.p&&k==r.k);
        for(int i=0;i<k;i++)assert(f>>r.dims[i]);
    }
    ifstream traces(dir+"/traces.csv");assert(getline(traces,line));
    if(line.size()&&line.back()=='\r')line.pop_back();
    assert(line=="p,k,q,a_4_8,a_4_9,a_4_11,a_4_12,a_4_14,a_4_15,a_4_17,a_5_8,a_5_10,a_5_12,a_5_14,a_5_16,a_5_18,a_5_20,a_5_22,a_6_8,a_6_9,a_6_10");
    vector<Row> work;
    for(auto& item:rows){
        Row& r=item.second;
        checkField(r);
        assert(getline(traces,line));
        int p,k,q; auto f=parser(line); assert(f>>p>>k>>q);
        assert(p==r.p&&k==r.k&&q==r.q);
        for(auto& t : r.traces) assert(f>>t);
        assert(!(f>>q));
        if(argc==2||r.q<=stoi(argv[2]))work.push_back(r);
    }
    assert(!getline(traces,line));
    auto start=chrono::steady_clock::now();
    int count=0;
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<int(work.size());i++){
        const Row& r=work[i]; Fq K(r);
        auto got=(r.k==1)?K.compute<true>():K.compute<false>();
        if(got!=r.traces){
            for(int j=0;j<18;j++)if(got[j]!=r.traces[j])cerr<<r.q<<", row "<<j<<": "<<got[j]<<" != "<<r.traces[j]<<"\n";
            abort();
        }
        #pragma omp critical
        {
            count++;
            if(count%2500==0||count==int(work.size()))
              cout<<count<<" of "<<work.size()<<" prime powers, "<<18*count<<" traces match; elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        }
    }
    return 0;
}
