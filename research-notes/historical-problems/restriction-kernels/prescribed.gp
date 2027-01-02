\\ Check the classical narrow four-rank appearing in Corollary 6.
\\ These computations do not build any of the elliptic curves.
P=[13,17,29,37,41,53,61,73,89];
counts=vector(4);
{for(mask=1,2^#P-1,
  if(hammingweight(mask)>4,next);
  Q=vecextract(P,mask); n=#Q; D=prod(j=1,n,Q[j]);
  A=matrix(n,n,i,j,if(i==j,0,kronecker(Q[i],Q[j])==-1));
  L=matdiagonal(vector(n,i,sum(j=1,n,A[i,j])))-A;
  k=n-matrank(Mod(L,2));
  b=bnfinit(x^2-D,1); if(!bnfcertify(b),error("class group verification"));
  c=bnfnarrow(b).cyc;
  if(sum(j=1,#c, c[j]%4==0)!=k-1,error("four-rank mismatch for ",D));
  counts[n]++;
  if(D==17*41||D==17*89,print("D = ",D,", narrow cyclic invariants ",c,", binary nullity ",k));
)}
if(counts!=[9,36,84,126],error("unexpected count"));
print("Verified by number of prime factors from one to four: ",counts);
