\\ Check the alternating matrix criterion in counting.tex at p=2, a=1.
\\ ell2cover is a separate algorithm for the twist. No analytic input.
default(realprecision,38);
E=ellinit([0,0,1,-1,1]);
h=x^3-4*x+10;
b=bnfinit(h);
if(!bnfcertify(b)||b.no!=1,error("cubic class group"));
eps=Mod(3-21*x-8*x^2,h);
if(norm(eps)!=1,error("wrong unit"));
cache=Map();
{readlabel(q)=
  my(P,j,s,z);
  if(mapisdefined(cache,q,&z),return(z));
  P=idealprimedec(b,q);
  if(#P!=2,error("not a transposition"));
  j=if(P[1].f==1,1,2);
  s=nfbasistoalg(b,bnfisprincipal(b,P[j])[2]);
  z=q*sign(norm(s))/s;
  if(norm(z)!=q^2,error("wrong norm"));
  if(polcoef(lift(z),1)%2,z*=eps);
  if(polcoef(lift(z),1)%2,error("dyadic test"));
  mapput(cache,q,lift(z));
  return(lift(z));
}
{edge(q,r)=
  my(R=polrootsmod(h,r),u);
  if(#R!=1,error("not one simple root"));
  u=kronecker(subst(readlabel(q),x,lift(R[1])),r);
  if(!u,error("symbol zero"));
  return((1-u)/2);
}
eligible(q)=kronecker(-611,q)==-1;
splitok(D)=D%8==1 && kronecker(D,13)==1 && kronecker(D,47)==1;
{test(V)=
  my(D=prod(i=1,#V,V[i]),A,k,l);
  A=matrix(#V,#V,i,j,if(i==j,0,edge(V[i],V[j])));
  if(A!=A~,error("asymmetry for ",D));
  k=#V-matrank(Mod(A,2));
  l=#ell2cover(elltwist(E,D));
  if(k!=l,error("Selmer dimension mismatch for ",[D,k,l]));
  return(k);
}
cap=50000;
counts=vector(3);
{forprime(i=3,sqrtint(cap),
  if(!eligible(i),next);
  forprime(j=i+1,cap\i,
    if(!eligible(j)||!splitok(i*j),next);
    k=test([i,j]); counts[k+1]++;
  )
)}
print("two primes, conductor <= ",cap,", histogram by nullity ",counts);
if(counts!=[87,0,77],error("unexpected two-prime histogram"));
cap=10000000;
counts=vector(5);
{forprime(i=3,sqrtnint(cap,4),
  if(!eligible(i),next);
  forprime(j=i+1,sqrtnint(cap\i,3),
    if(!eligible(j),next);
    forprime(k=j+1,sqrtint(cap\(i*j)),
      if(!eligible(k),next);
      forprime(l=k+1,cap\(i*j*k),
        if(!eligible(l)||!splitok(i*j*k*l),next);
        m=test([i,j,k,l]); counts[m+1]++;
      )
    )
  )
)}
print("four primes, conductor <= ",cap,", histogram by nullity ",counts);
if(counts!=[160,0,166,0,2],error("unexpected four-prime histogram"));
print("All matrix nullities agree with independent two-cover dimensions.");
quit;
