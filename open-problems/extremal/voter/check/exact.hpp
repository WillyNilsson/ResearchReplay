#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>

namespace exact {
using I = std::int64_t;
using W = __int128;
using std::vector;
using std::max;
using std::min;
#define REQUIRE(c) do { if(!(c)) {std::fprintf(stderr,"%s:%d: %s\n",__FILE__,__LINE__,#c); std::abort();} } while(false)

constexpr int q=36, MAX_K=8, M=1<<MAX_K;
constexpr I Q=I(1)<<q;
inline I fit(W x){
  REQUIRE(x>=std::numeric_limits<I>::min() && x<=std::numeric_limits<I>::max());
  return (I)x;
}
inline I up(W x){ return fit(-((-x)>>q)); }
inline I down(W x){ return fit(x>>q); }
inline I mul(I a,I b){return down(W(a)*b);}
inline I series_upper(I a,I b){REQUIRE(a>=0&&b>0);return fit((W(a)*Q+b-1)/b);}
inline I series_lower(I a,I b){REQUIRE(a>=0&&b>0);return fit(W(a)*Q/b);}
inline I sqrt_floor(W a){
  REQUIRE(0<=a && a<=(W(1)<<92));
  I r=I(std::sqrt(double(a)));
  while(W(r)*r>a)--r;
  while(W(r+1)*(r+1)<=a)++r;
  return r;
}
inline I root(I x){return sqrt_floor(W(x)*Q);}
inline I rounded(double x,I lo,I hi){
  if(!std::isfinite(x))return lo;
  double y=x*Q;
  if(y<=double(lo))return lo;
  if(y>=double(hi))return hi;
  return std::clamp<I>(I(y),lo,hi);
}

// Natural logarithm rounded outwards, argument x/Q between 2^-21 and 1.
// Internal scale L=2^55. For z=(A-B)/(A+B) we sum
// log(A/B)=2 sum z^(2j+1)/(2j+1). The positive inputs satisfy
// 0<=z<=1/3 for the table or z<1/2048 for the short residual series.
struct Log {
  static constexpr int l=55;
  static constexpr I L=I(1)<<l;
  std::array<I,2049> tab{};
  static I small(I A,I B,int n){
    REQUIRE(A>=B && A<=2*B && B>0 && B<=2*Q);
    I z=fit(W(A-B)*L/(A+B)), zz=fit((W(z)*z)>>l);
    I p=z,u=0;
    for(int j=0;j<n;j++){
      u+=p/(2*j+1);p=fit((W(p)*zz)>>l);
    }
    return 2*u;
  }
  Log(){for(int i=1024;i<=2048;i++)tab[i]=small(i,1024,18);}
  // Each call to small rounds down and loses <256/L including truncation.
  // Hence zeta +/- bounds below cover all 21 scale shifts and two terms.
  I lower(I x)const{
    REQUIRE(x>=(Q>>21) && x<=Q);
    int h=q-(63-__builtin_clzll((unsigned long long)x));
    I y=x<<h, j=y>>(q-10), b=j<<(q-10);
    REQUIRE(1024<=j&&j<=2048);
    I zeta=h*tab[2048]-tab[j]-small(y,b,2);
    return (zeta-8192)>>(l-q);
  }
  // Returns an upper bound on -log(x/Q), using lower plus 2 units of Q^-1.
  I upper(I x)const{return lower(x)+2;}
};
inline const Log logarithm;

// Lower supporting plane A*a-B*X-D*Y for the homogeneous cost.
// The slope is dyadic, and each h,k can be given by a search heuristic.
struct Tangent {
  I A,B,D;
  Tangent()=default;
  Tangent(I h,I k){
    REQUIRE(h>=1&&h<=Q-(Q>>21)&&k>=1&&k<=Q-(Q>>21));
    I r=logarithm.upper(Q-h),s=logarithm.lower(Q-k);
    A=fit((W(h)*h*(2*Q-h))>>(2*q))+s-k+I((W(k)*k)>>(q+1));
    B=max<I>(0,r-h-fit((-W(h)*h*(2*h-Q))>>(2*q+1)));
    D=max<I>(0,series_upper(k,Q-k)-s-I((W(k)*k)>>(q+1)));
    REQUIRE(-4<=A && A<=20*Q && B<=20*Q && D<=Q*(I(1)<<21));
  }
};

struct Mass {
  int k=0,d=0;
  I a[MAX_K]{},nu=0;   // floor of normalized masses
  vector<I> p;         // floor of mass of each subset
  vector<I> r;         // chosen entropy tangency points
  I ent[MAX_K+1]{}, Z=0;
  // integer unnormalized masses w[0..k-1] and integer denominator H
  Mass()=default;
  Mass(int K,const I *w,I H):k(K),d(1<<K),p(d,0),r(d/2){
    REQUIRE(1<=k&&k<=MAX_K&&0<H&&H<(I(1)<<53));
    I m[M]{};
    for(int j=0;j<k;j++){
      REQUIRE(0<w[j]&&w[j]<=H);
      a[j]=series_lower(w[j],H);
      REQUIRE(a[j]>=Q/8192);
    }
    for(int s=1;s<d;s++){
      m[s]=m[s&(s-1)]+w[__builtin_ctz(s)];
      REQUIRE(m[s]<=H);p[s]=series_lower(m[s],H);
    }
    I v=H-m[d-1];nu=series_lower(v,H);
    REQUIRE(v==0||nu>0);
    // Entropy tangents and the PSD matrix for the initial perspective.
    I V[MAX_K][MAX_K]{};
    for(int s=0;s<d/2;s++){
      I P=2*m[s]+v,R=2*H-P;
      REQUIRE(0<=P&&P<2*H);
      I e=std::clamp<I>(series_lower(P,2*H),Q/5000,Q-Q/5000);
      r[s]=e;
      I l=logarithm.upper(e),h=logarithm.upper(Q-e);
      ent[k]+=l+h;
      I a0=series_upper(P,R),a1=s?series_upper(R,P):0;
      REQUIRE(a0<=16384*Q && a1<=16384*Q);
      for(int i=0;i<k;i++){
        int b=(s>>i)&1;ent[i]+=2*(b?l:h);
        for(int j=0;j<=i;j++)
          V[i][j]+=b!=((s>>j)&1)?-Q:b?a1:a0;
      }
    }
    for(int i=0;i<=k;i++)ent[i]=(ent[i]+d-1)/d;
    for(int i=0;i<k;i++)for(int j=0;j<=i;j++){
      I z=V[i][j], u=a[i]+(z>0), vj=a[j]+(z>0);
      // V entries must be divided by d, subset S and complement paired.
      I avg=-((-z)>>k); V[i][j]=fit(-((-W(avg)*u*vj)>>(2*q)));
    }
    I b[MAX_K]{};
    for(int i=0;i<k;i++){
      I x=a[i],y=x+1;
      I den=Q-x+fit(-((-W(y)*y*y)>>(2*q)));
      b[i]=fit((W(x)*x*max<I>(0,Q-y))/(W(den)*Q));
      REQUIRE(b[i]>=0&&b[i]<=Q);
    }
    Z=-Q;
    for(int f=0;f<d;f++){
      I z=0;
      W cost=0;
      for(int i=0;i<k;i++){
        int g=(f>>i)&1;
        if(g){
          z+=V[i][i];for(int j=0;j<i;j++)if((f>>j)&1)z+=2*V[i][j];
        }
        // Residual feature zero. Count all mass of the same feature except site i.
        I B=p[(g?f:d-1-f)^(1<<i)]+(g?0:nu);
        cost+=W(B)*b[i];
      }
      Z=max<I>(Z,z-fit(cost>>(q+2)));
    }
    REQUIRE(-Q<=Z&&Z<=Q);
  }
  // Entropy tangent of this mass evaluated at another mass.
  I H(const Mass &x)const{
    W z=W(ent[k])*(x.nu+1);
    for(int i=0;i<k;i++)z+=W(ent[i])*(x.a[i]+1);
    return up(z);
  }
  I allowance(const Mass &x)const{
    // Pair correction for the quadratic and bonus, less the entropy gain.
    I L=std::abs(nu-x.nu)+1;
    W B=0,D=0,F=0;
    for(int i=0;i<k;i++){
      I t=std::abs(a[i]-x.a[i])+1;
      L+=t; B+=W(t)*t;D+=W(t)*(a[i]+x.a[i]+2);
    }
    for(int s=0;s<d/2;s++){
      I t=r[s]-x.r[s]; F+=W(t)*t;
    }
    return fit(-((-(B+W(L)*(up(D)+2*(sqrt_floor(B)+1))))>>(q+3)))
           -fit((4*F)>>(q+k));
  }
};

struct Direction {
  I a,x,y,lo,hi;
  Direction()=default;
  // At residual endpoint 0 or nu the cross coefficient for U_s-U_{s^i}
  // is a*m_i+x*p_y+y*p_z+lo*nu or the same with hi replacing lo.
  Direction(Tangent t,I bs,I by){
    a=t.A+bs;x=-t.B;y=-t.D;
    lo=y+((bs-by)>>1);hi=x+((by-bs)>>1);
  }
  inline void add(const Mass &m,int i,int h,int z,W &lo0,W &hi0)const{
    I l=m.p[h],r=m.p[z],v=m.nu;
    W u=W(a)*(m.a[i]+(a<0))+W(x)*(l+(l>0))+W(y)*(r+(r>0));
    lo0+=u+W(lo)*(v+(v>0&&lo<0));
    hi0+=u+W(hi)*(v+(v>0&&hi<0));
  }
};

struct Strategy {
  int k=0,d=0;
  vector<I> b;vector<Direction> dir;
  Strategy()=default;
  template<class GetB, class GetPlane>
  void init(int K,GetB slope,GetPlane plane){
    REQUIRE(1<=K&&K<=MAX_K); k=K;d=1<<k;
    b.resize(d);dir.resize(k*d/2);
    for(int s=0;s<d/2;s++){
      I r=rounded(slope(s),-8*Q,8*Q);
      b[s]=r;b[d-1-s]=-r;
    }
    int id=0;
    for(int s=1;s<d;s++)for(int l=s;l;l&=l-1){
      int i=__builtin_ctz(l),h=s^(1<<i);
      auto [u,v]=plane(s,i);
      I a=rounded(u,1,Q-(Q>>21)),c=rounded(v,1,Q-(Q>>21));
      dir[id++]=Direction(Tangent(a,c),b[s],b[h]);
    }
    REQUIRE(id==d*k/2);
  }
  I boundary(const Mass &x)const{return down(W(b[0])*(x.nu+(x.nu>0&&b[0]<0)));}
};

constexpr I BAD=100*Q;

// Return a certified upper bound for the pair objective. All constraints
// are checked with directed rounding, regardless of how the slopes arose.
inline I pairbound(const Mass &m,const Strategy &v,const Mass &n,const Strategy &w){
  int k=m.k,d=m.d;
  REQUIRE(k==v.k&&k==n.k&&k==w.k);
  I A[M*MAX_K],U[M];
  int id=0;
  for(int s=1;s<d;s++)for(int l=s;l;l&=l-1){
    int i=__builtin_ctz(l),h=s^(1<<i),z=d-1-s;
    W l0=0,l1=0;
    v.dir[id].add(n,i,h,z,l0,l1);
    w.dir[id].add(m,i,h,z,l0,l1);
    ++id;
    W a=min(l0,l1)>>q;
    if(a< -20*Q)return BAD;
    A[s*k+i]=A[z*k+i]=I(min<W>(a,20*Q));
  }
  for(int s=0;s<d/2;s++)for(int i=0;i<k;i++)
    if(A[s*k+i]+A[(s^(1<<i))*k+i]<0)return BAD;
  std::fill(U,U+d,20*Q); U[0]=U[d-1]=0;
  // Relative values. Fix the two unanimous states to 0.
  for(int it=0;it<=d/2;it++){
    bool changed=false;
    for(int s=0;s<d/2;s++){
      I z=U[s];
      for(int i=0;i<k;i++)z=min(z,U[s^(1<<i)]+A[s*k+i]);
      if(z<U[s]){
        if(!s||z< -20*Q)return BAD;
        U[s]=U[d-1-s]=z;changed=true;
      }
    }
    if(!changed){
      I R=0;for(int s=0;s<d;s++)R+=U[s];
      I base=(v.boundary(n)+w.boundary(m))>>1;
      return m.H(n)+n.H(m)+m.Z+n.Z+m.allowance(n)-base-(R>>k);
    }
  }
  return BAD;
}

} // namespace exact
