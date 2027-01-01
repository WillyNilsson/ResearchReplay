\\ Direct tests for cyclic fields specified by tame Dirichlet characters.
\\ Each row is [p,n,q,g,r,h,j,e,inert]. The character to Z/n takes
\\ g modulo q to 1 and h modulo r to j*(n/p).
E=ellinit([0,0,1,-1,1]);
{C=[[2,8,2129,3,29,2,1,1,1],
    [2,8,2129,3,181,2,1,1,0],
    [2,8,7489,7,1697,3,1,2,1],
    [3,9,20143,5,3391,3,1,1,1],
    [3,9,20143,5,7867,3,1,1,0],
    [5,25,142501,11,8761,23,4,1,1],
    [5,25,142501,11,779111,11,2,2,1],
    [5,25,142501,11,368231,17,4,1,0],
    [5,25,142501,11,2219351,14,2,2,0]];}
{for(i=1,#C,
  A=C[i]; p=A[1]; n=A[2]; P=n/p; q=A[3]; g=Mod(A[4],q);
  r=A[5]; h=Mod(A[6],r); j=A[7]; S=Set([2,p,13,47]);
  if(!isprime(q)||!isprime(r)||q==r||setsearch(S,q)||setsearch(S,r),error("conductor"));
  if(znorder(g)!=q-1||znorder(h)!=r-1||(q-1)%n||(r-1)%p||j%p==0,error("local data"));
  if(((q-1)/2+P*j*(r-1)/2)%n,error("infinite place"));
  if(ellcard(E,q)%p==0,error("old prime is visible"));
  G=ellgroup(E,r); e=sum(k=1,#G,G[k]%p==0);if(e!=A[8],error("visible type"));
  inert=(Mod(r,q)^((q-1)/p)!=1);if(inert!=A[9],error("splitting in first field"));
  w=vector(#S);
  for(k=1,#S,
    D=Mod(S[k],q)^((q-1)/n);
    if(D^p!=1,error("old field splitting"));
    w[k]=sum(l=0,p-1,l*(D==g^((q-1)/p*l)));
    if(Mod(S[k],r)^((r-1)/p*j)*h^((r-1)/p*w[k])!=1,error("top field splitting"));
  );
  disc=prod(k=1,n-1,q*if(k%p, r, 1));
  if(disc!=q^(n-1)*r^(n-P),error("discriminant"));
  print([n,q,r]," S=",S," old=",w," group=",G," inert=",inert," discriminant=",disc);
)}
print("All nine character and local tests passed.");
quit;
