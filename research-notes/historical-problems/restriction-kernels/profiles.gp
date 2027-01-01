\\ Independent integral calculation of the common cyclic maximizers.
\\ Each column is a monomial evaluated in the indicated quotient rings.
\\ The integer change of lattice must intertwine the actions even before
\\ reduction mod two. Also check actual prime splittings in three fields.
{
cert=0; positions=0;
for(d=1,6,
  n=2^d; P=matrix(n,n,i,j,(i-1==j%n));
  for(s=0,d,
    m=2^(d-s);
    f=concat([x^m-1],vector(s,k,x^(m*2^(k-1))+1));
    V=matrix(n,n); U=matrix(n,n); off=0;
    for(k=1,#f,
      z=poldegree(f[k]);
      for(j=1,n,
        a=lift(Mod(x^(j-1),f[k]));
        for(i=1,z,V[off+i,j]=polcoef(a,i-1));
      );
      for(j=1,z,
        a=lift(Mod(x^j,f[k]));
        for(i=1,z,U[off+i,off+j]=polcoef(a,i-1));
      );
      off+=z;
    );
    if(off!=n || V*P!=U*V,error("intertwiner"));
    D=matsnf(V);
    if(D[1]!=2^s || D[n]!=1,error("integral exponent"));
    cert++;
    W=matid(n);
    for(t=0,n-1,
      c=gcd(n,t); j=valuation(n/c,2);
      if(n-matrank(Mod(W-matid(n),2))!=c*(1+min(s,j)),error("rank"));
      W=W*U; positions++;
    );
    if(W!=matid(n),error("order"));
  );
);
print("Integral maps with exact Smith exponent ",cert,", all power ranks ",positions);
}
{
E=ellinit([0,0,0,-1,0]);
for(i=1,3,
  p=[5,17,17][i]; d=[2,3,4][i]; n=2^d;
  P=polsubcyclo(p,n); if(type(P)=="t_VEC",P=P[1]);
  if(!polisirreducible(P) || poldegree(P)!=n,error("field"));
  disc=poldisc(P); nums=vector(d+1);
  forprime(q=3,1100,
    if(disc%q==0 || q==p,next);
    g=ellgroup(E,q); if(#g!=2 || g[2]%2,error("2-torsion"));
    factors=factormod(P,q)[,1];
    deg=znorder(Mod(q,p)^((p-1)/n));
    if(#factors*deg!=n,error("splitting"));
    for(t=1,#factors,if(poldegree(factors[t])!=deg,error("degree")));
    nums[1+valuation(deg,2)]++;
  );
  print("conductor ",p," degree ",n," counts by residue degree 1,2,... ",nums);
);
}
\\ In the bases (first n-1 components, last = minus their sum)
\\ for the norm kernel, form the two integral maps independently.
{
for(n=2,70,
  V=matrix(n,n,i,j,if(j==1,1,if(i==n,-1,i==j-1)));
  R=matrix(n,n,i,j,(i-1==j%n));
  D=matid(n)-R;
  U=matrix(n,n,i,j,if(i==1,1,D[i-1,j]));
  if(V*U!=matrix(n,n,i,j,1)+D,error("norm plus difference"));
  if(abs(matdet(U))!=n || abs(matdet(V))!=n,error("index"));
  if(n==2 && V*U!=2*matid(n),error("quadratic product"));
  Q=U*V;
  if(Q[1,1]!=n || sum(i=2,n,abs(Q[1,i])+abs(Q[i,1]))!=0,error("off block"));
  for(j=2,n,if(V*Q[,j]!=D*V[,j],error("sum-zero block")));
);
print("Cyclic norm and difference maps through degree 70");
}
\\ Check the two possible local dimensions for the example with a tie.
{
A=ellinit([0,1,0,2,0]); B=ellinit([0,-2,0,-7,0]);
ct=0; coin=[0,0,0];
forprime(q=3,3500,
  if(q==7,next);
  a=(#polrootsmod(x^3+x^2+2*x,q)==3);
  b=(#polrootsmod(x^3-2*x^2-7*x,q)==3);
  if(a!=(kronecker(-7,q)==1)||b!=(kronecker(2,q)==1),error("wrong fields"));
  if(ellap(A,q)!=ellap(B,q),error("local traces"));
  coin[b-a+2]++; ct++;
);
print("Local comparison on ",ct," primes by gain -1,0,1 ",coin);
}
