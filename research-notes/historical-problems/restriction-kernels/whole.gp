\\ Independent finite-field and number-field checks for whole.tex.
\\ The two-cover calculation is supplemental to the direct descent.
default(realprecision,38);
E=ellinit([0,0,1,-1,1]); q=1297; r=5;
f=x^4-2*q*r*x^2+q*r^2;
K=nfinit(f);
print("quartic polynomial ",f);
print("Galois group ",polgalois(f));
print("field discriminant ",[K.disc,q^3*r^2]);
vlist=[2,13,47,r,q];
for(i=1,#vlist,P=idealprimedec(K,vlist[i]);print("prime and ramification-degree pairs ",[vlist[i],vector(#P,j,[P[j].e,P[j].f])]));
print("finite groups ",[ellgroup(E,q),ellgroup(E,r)]);
h=x^3-4*x+10; H=bnfinit(h);
print("cubic data ",[H.disc,H.no,H.fu]);
print("roots ",[polrootsmod(h,q),polrootsmod(h,r)]);
T=elltwist(E,q);
print("rational torsion on twist ",elltors(T));
print("basis of two-covers for twist ",ell2cover(T));
print("rank diagnostics ",ellrank(T)[1..3]);
quit;
