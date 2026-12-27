/* Independent numerical check of the asymptotic expansion for double stars.
   Build with c++ -O3 -std=c++17 pure_check.cpp -o pure_check.
   The proof does not use this calculation. */
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using T = long double;
constexpr int width = 7;
struct Row {
   T rate[2*width+1]{}, escape{}, rhs{1}, total{};
   bool valid{};
};
bool state_ok(int count, int hub, int size) {
   return count >= hub && count-hub < size;
}
struct Result { T full, pair; };
Result mean(int a,int b){
  std::vector<T> lower(4*(a+1)), current(4*(a+1));
  std::vector<Row> matrix(4*(a+1));
  auto idx=[](int k,int f,int g){return 4*k+2*f+g;};
  T pair{};
  for(int s=2;s<=a+b;s++){
    int lo=4*std::max(0,s-b),hi=4*std::min(s,a)+3;
    std::fill(matrix.begin()+lo,matrix.begin()+hi+1,Row{});
    for(int i=lo;i<=hi;i++){
      int k=i/4,f=i/2%2,l=s-k,g=i%2;
      if(!state_ok(k,f,a)||!state_ok(l,g,b))continue;
      auto & R=matrix[i]; R.valid=true;
      auto jump=[&](T rate,int u,int x,int v,int y){
         if(rate==0)return;
         int j=idx(u,x,y);
         if(u+v==s){
            if(j==i||abs(j-i)>width)std::abort();
            R.rate[width+j-i]+=rate;
         }else{
            R.escape+=rate;
            R.rhs+=rate*lower[j];
         }
      };
      if(!f)jump(T(k)/a,k,1,l,g);
      else {
        jump(a-k,k,0,l,g);
        jump(k-1,k-1,0,l,g);
        jump(T(k-1)/a,k-1,1,l,g);
        jump(1.L/b,k-1,0,l+1-g,1);
      }
      if(!g)jump(T(l)/b,k,f,l,1);
      else {
        jump(b-l,k,f,l,0);
        jump(l-1,k,f,l-1,0);
        jump(T(l-1)/b,k,f,l-1,1);
        jump(1.L/a,k+1-f,1,l-1,0);
      }
    }
    // Eliminate each state by summing its positive transition rates,
    // updating the remaining exit and transition rates separately.
    for(int i=lo;i<=hi;i++){
       Row & R=matrix[i];
       if(!R.valid)continue;
       R.total=R.escape;
       int top=std::min(hi,i+width);
       for(int j=i+1;j<=top;j++) R.total+=R.rate[width+j-i];
       if(!(R.total>0))std::abort();
       for(int j=i+1;j<=top;j++){
          Row & A=matrix[j]; if(!A.valid||!A.rate[width+i-j])continue;
          T mult=A.rate[width+i-j]/R.total;
          A.escape+=mult*R.escape;
          A.rhs+=mult*R.rhs;
          for(int u=i+1;u<=top;u++) if(u!=j)
             A.rate[width+u-j]+=mult*R.rate[width+u-i];
       }
    }
    for(int i=hi;i>=lo;i--){
      Row &R=matrix[i]; if(!R.valid)continue;
      T v=R.rhs;
      for(int j=i+1;j<=std::min(hi,i+width);j++)
         v+=R.rate[width+j-i]*current[j];
      current[i]=v/R.total;
    }
    if(s==2)pair=current[idx(1,0,0)];
    std::swap(lower,current);
  }
  return {lower[idx(a,1,1)],pair};
}
T isolated(int a){
   T H=0;
   for(int k=1;k<=a;k++)H+=1.L/k;
   return (H+(a-1.L)*(a-1.L))*a/(a+1.L)-1;
}
T correction(int n){
   // independent rate k(k-1) pure death chains started at n each
   std::vector<T> p(n+1),H(n+1);
   p[n]=1;
   for(int k=1;k<=n;k++)H[k]=H[k-1]+1.L/k;
   T c=0;
   for(int k=n;k>=1;k--){
      for(int l=n;l>=1;l--){
         if(k==1&&l==1)continue;
         T r=k*(k-1.L),s=l*(l-1.L),time=p[l]/(r+s);
         p[l]=time*r;
         p[l-1]+=time*s;
         T R=k==1 ? H[l]/2-1.L/(l+1)-.5L+.5L/l : -.5L/r+.5L/l/(l+1);
         c+=2*k*time*R;
      }
   }
   return c;
}
int main(int argc,char**argv){
   int top=argc>1?std::atoi(argv[1]):256;
   std::printf("a,b,correction_partial,correction_observed,mean_step_time,coefficient_N^2_balanced,loss_over_n_from_one_transfer\n");
   for(int a=4;a<=top;a*=2){
     T c=correction(a);
     for(int b:{a,a+1}){
       auto X=mean(a,b);
       auto Y=mean(a-1,b+1);
       T N=a+b,n=N/2,Sa=a-1+1.L/a,Sb=b-1+1.L/b;
       T correctionObserved=(X.full-X.pair-(Sb*isolated(a)+Sa*isolated(b))/(Sa+Sb))/n;
       T coeff=(X.full-N*N*N/16-3*N*N/8)/N;
       T loss=(X.full-Y.full)/n;
       std::printf("%d,%d,%.11Lf,%.11Lf,%.8Lf,%.11Lf,%.11Lf\n",a,b,c,correctionObserved,X.full*N,coeff,loss);
       std::fflush(stdout);
     }
   }
}
