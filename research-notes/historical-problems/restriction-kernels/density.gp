\\ Local inputs for the explicit example in density.tex.
E=ellinit([0,0,0,-1,0]);
V=[113,257,337,353];
for(i=1,#V,q=V[i]; C=ellgroup(E,q); if(!isprime(q)||#C!=2||C[2]%8,error("bad prime")); print(q," ",C))
{
for(k=0,1,
  d=(2*k+1)*factorback(V);
  R=matrix(#V,#V,i,j,(1-kronecker(if(i==j,d/V[i],V[j]),V[i]))/2);
  print(d," ",R," rank ",matrank(Mod(R,2)));
  if(matrank(Mod(R,2))!=2+2*k,error("rank"))
);
}
