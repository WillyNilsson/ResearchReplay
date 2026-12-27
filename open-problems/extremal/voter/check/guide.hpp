#pragma once
#include "exact.hpp"
#include <bits/stdc++.h>
using namespace std;
using VD=vector<double>;
constexpr int K=10, D=1<<K;
struct S {double u,b;};
struct Plane {double a,x,y,h,k;
 // lower bound on D= a(E-G) as A*a-B*x-C*y
 static Plane tangent(double a,double x,double y){

  if(x<=0.0)x=a*1e-10;
  if(y<=0.0)y=a*1e-10;
  double h=a/(a+x), k=a/(a+y), r=log1p(a/x), s=log1p(a/y);
  // D=(x log(x/(x+a))+a - a²x/2(x+a)²)+(y+a)log((y+a)/y)-a-a²/2(y+a).
  // dD/da=h - h*(1-h)^2 + s - k + k²/2.
  return {h*h*(2-h)+s-k+.5*k*k,r-h+.5*h*h*(2*h-1),a/y-s-.5*k*k,h,k};
 }
 double operator()(double m,double t,double q)const{return a*m-x*t-y*q;}
};
struct Case {
 int n,d; double v; VD m,p; vector<S> R;vector<vector<pair<double,double>>> H;
 double H0,MB,S2;
 void cap(vector<pair<double,double>>& l,double A,double B){
  bool need=false;for(auto [x,y]:l)if(y<A+B*x-1e-14)need=true;
  if(!need)return;
  vector<pair<double,double>> z;double old=0.,x0=0.;
  for(auto [x,y]:l){double t=y-A-B*x;
   if(t*old<0.){double w=x0+(x-x0)*(old/(old-t));z.push_back({w,A+B*w});}
   z.push_back({x,max(y,A+B*x)});old=t;x0=x;
  }
  l=move(z);
 }
 void init(const VD &r){
  m=r;n=m.size();d=1<<n;p.assign(d,0);R.assign(d,{0,0});H.assign(d*n,{});
  S2=0;
  for(int s=1;s<d;s++)p[s]=p[s&(s-1)]+m[__builtin_ctz(s)];
  v=max(0.,1-p.back());
  S2=sqrt(v);for(double x:m)S2+=sqrt(x);S2*=S2;
  H0=0;
  for(int s=0;s<d;s++){
   double t=p[s]+v/2; if(t>0)H0-=2*t*log(t)/d;
   for(int i=0;i<n;i++)if((s>>i)&1){
    double a=m[i],x=p[s]-a,y=p[(d-1)^s];auto &L=H[n*s+i];
    int N=v>1e-10?5:1; double D0[]={.001,.15,.5,.85,.999}; vector<S> P;
    for(int j=0;j<N;j++){
     double t=v*D0[j];auto f=Plane::tangent(a,x+t,y+v-t);P.push_back({f(a,x,y+v),f.y-f.x});
    }
    L.push_back({0,P.front().u});
    for(int j=1;j<N;j++){
     if(P[j].b-P[j-1].b<=1e-12)continue;
     double t=(P[j-1].u-P[j].u)/(P[j].b-P[j-1].b); if(t>0&&t<v)L.push_back({t,P[j].u+t*P[j].b});
    }
    L.push_back({v,P.back().u+P.back().b*v});cap(L,0.,0.);
   }
  }
 }
 void lift(const vector<S> &old){if(old.empty())return;
   REQUIRE(old.size()==unsigned(d/2));
   for(int s=0;s<d;s++){R[s]=old[s%(d/2)]; R[s].u+=R[s].b*m.back()*(s<d/2?-.5:.5);}

  for(int s=1;s<d;s++)for(int l=s;l;l&=l-1){int i=__builtin_ctz(l),y=s^(1<<i);double b=R[s].b-R[y].b;cap(H[n*s+i],R[s].u-R[y].u-m[i]*R[s].b-b*v/2,b);}
 }
 double choose(int rounds=50,double max0=3){
  double quality=0;
  for(int z=0;z<rounds;z++){
   double error=0;
   for(int s=0;s<d/2;s++){
    int u=d-1-s;
    double b=R[s].b,t=R[s].u;
    if(s==0){
     b=max0;
     for(int i=0;i<n;i++){
      S y=R[u^(1<<i)];
      for(auto [a,c]:H[n*u+i])b=min(b,(y.u+y.b*(a-v/2)+c)/(v-a+m[i]));
     }
     t=b*v/2;
    }else{
     S V[K*32];int h=0;
     for(int i=0;i<n;i++){
      int j=((s>>i)&1)?s:u; S y=R[j^(1<<i)];
      for(auto [a,c]:H[n*j+i]){REQUIRE(h<K*32);V[h++]={y.u+y.b*(a-v/2)+c,(m[i]+v/2-a)*(j==s?1:-1)};}
     }
     double L=-1e30,B=1e30;
     if(v>m.back()+1e-14) for(int l=0;l<h;l++){
      auto [A,c]=V[l];double g=max(0.,A+c*b-t);
      if(c<v/2-1e-12)B=min(B,b+g/(v/2-c));
      if(c>-v/2+1e-12)L=max(L,b-g/(v/2+c));
     }
     for(int it=0;it<10;it++){
      double P=1e30,N=1e30,C=1e30;int p=-1,q=-1;
      for(int l=0;l<h;l++){
       auto [a,c]=V[l];double r=a+b*c;
       if(c>1e-12){if(r<P){P=r;p=l;}}
       else if(c<-1e-12){if(r<N){N=r;q=l;}}
       else C=min(C,a);
      }
      t=min({P,N,C});
      if(abs(P-N)<1e-12)break;
      if(p<0||q<0)break;
      b=(V[q].u-V[p].u)/(V[p].b-V[q].b);
     }
     if(b<L||b>B){b=min(B,max(b,L));t=1e30;for(int l=0;l<h;l++)t=min(t,V[l].u+b*V[l].b);}
    }
    error=max(error,max(abs(R[s].u-t),abs(R[s].b-b)*v/2));
    double rho=(v>m.back()+1e-14 ?.45:1.0); t=R[s].u*(1-rho)+t*rho; b=R[s].b*(1-rho)+b*rho;
    R[s]={t,b};R[u]={t,-b};
   }
   if(error<1e-8)break;
  }
  for(auto a:R)quality+=a.u/d;
  return quality;
 }
};
struct Template {
 int k,d; VD m,p; double v; vector<S> R;vector<Plane>plane;
 void support(){
  plane.resize(k*d);
  for(int s=1;s<d;s++)for(int l=s;l;l&=l-1){
    int i=__builtin_ctz(l),y=s^(1<<i),z=d-1-s;double h=R[y].b-R[s].b,a=m[i],x=p[y],w=p[z];
    double A=0.,B=v;
    if(v>1e-12)for(int j=0;j<18;j++){
     double t=(A+B)/2;auto Y=Plane::tangent(a,x+t,w+v-t);
     if(Y.y-Y.x+h>0)B=t;else A=t;
    }
    double t=(A+B)/2;double X=x+t,Y=w+v-t;
    // regularize c near zero support
    double target=R[s].u-R[y].u-a*R[s].b;
    double dx=max(1e-12,.002),dy=max(1e-12,.01);
    for(int j=0;j<12;j++){
     auto G=Plane::tangent(a,max(X,dx),max(Y,dy));
     plane[s*k+i]=G;
     if(G(a,x+v/2,w+v/2)-abs(G.y-G.x+h)*v/2>=target+1e-8*a*a)break;
     dx/=4;dy/=4;
    }
   }
 }
 void symm(){
  vector<S> A(d);vector<int> cnt(d),key(d);for(int s=0;s<d;s++){
   int t=0;for(int z=s;z;z&=z-1){int i=__builtin_ctz(z);while(i&&m[i-1]==m[i])i--;while(t>>i&1)i++;t|=1<<i;}
   key[s]=t;A[t].u+=R[s].u;A[t].b+=R[s].b;cnt[t]++;
  }
  for(int s=0;s<d;s++){int t=key[s];R[s]={A[t].u/cnt[t],A[t].b/cnt[t]};}
 }
 Template()=default;
 Template(const Case &c):k(c.n),d(c.d),m(c.m),p(c.p),v(c.v),R(c.R){symm();}
 void setup(double scale,double theta,double threshold){
  for(auto &x:R)x.u*=scale,x.b*=scale;
  if(theta>0&&k>=3&&v>m.back()/threshold){
    auto C=[](double a,double x,double y){
      if(x==0||y==0)return 5.;
      return Plane::tangent(a,x,y)(a,x,y);
    };
    for(int rep=0;rep<4;rep++)for(int i=k-1;i>=0;i--){
      double a=m[i];if(v<=a/threshold)continue;
      for(int s=0;s<d;s++)if((s>>i)&1){
       int y=s^(1<<i),q=d-1-s;
       double x=p[y],w=p[q];double size=C(a,x+v,w)+C(a,w+v,x);
       double M=theta*size/(v*threshold-a);double dif=R[s].b-R[y].b;
       if(dif>M){R[s].b-=(dif-M)/2;R[y].b+=(dif-M)/2;}
      }
    }
  }
  support();
 }
 void transfer(exact::Strategy &str)const{
   str.init(k,[this](int s){return R[s].b;},[this](int s,int i){
     auto z=plane[k*s+i];return make_pair(z.h,z.k);
   });
 }
};
