\\ Field arithmetic, reduction data and quadratic twists for binary.tex.
E=ellinit([0,0,1,-1,1]);
cases=[[89,1753,56,391],[29,1621,128,175],[29,2341,200,167]];
{for(i=1,#cases,
  C=cases[i]; q=C[1];r=C[2];u=C[3];v=C[4];D=q*r;
  if(u^2+v^2!=D,error("radicand"));
  f=x^4-2*D*x^2+D*v^2;K=nfinit(f);
  print("conductor and polynomial ",D," ",f);
  print("group and discriminant ",polgalois(f)," ",K.disc);
  if(K.disc!=D^3||polgalois(f)[3]!=1,error("field"));
  for(j=1,3,p=[2,13,47][j];if(#idealprimedec(K,p)!=4,error("splitting")));
  for(j=1,2,p=[q,r][j];if(idealprimedec(K,p)[1].e!=4,error("ramification")));
  print("finite groups ",ellgroup(E,q)," ",ellgroup(E,r));
  T=elltwist(E,D); Z=ell2cover(T);
  if(#Z,error("quadratic twist"));
  print("basis of two-covers for quadratic twist ",Z);
)}
print("All three quartics passed field checks.");
quit;
