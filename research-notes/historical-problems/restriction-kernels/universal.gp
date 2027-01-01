\\ Independent arithmetic inputs for the cyclic quartic example in universal.tex.
\\ The real quantities are diagnostics only. The paper bounds the series exactly.
default(realprecision,38);
E=ellinit([0,0,1,-1,1]);
q=2753; l=3929;
print("invariants ",[E.c4,E.c6,E.disc,E.j]);
print("global reduction ",ellglobalred(E));
print("real diagnostic ",[ellL1(E,0),ellbsd(E)]);
print("first coefficients ",ellan(E,12));
print("torsion and rank bounds ",[elltors(E),ellrank(E)]);
print("prime tests ",[isprime(q),isprime(l),kronecker(l,q)]);
print("finite groups ",[ellgroup(E,q),ellgroup(E,l)]);
print("residues q ",[lift(Mod(x,q)^((q-1)/4))|x<-[2,13,47]]);
print("residues l ",[lift(Mod(x,l)^((l-1)/4))|x<-[2,13,47]]);
x=-687/1600; y=1543/32000;
print("point on the twist ",q*y^2==4*x^3-4*x+5);
print("twist rank diagnostics ",[ellrank(elltwist(E,q))[1..3],ellrank(elltwist(E,q*l))[1..3]]);
print("quartic field conductor and discriminant ",[q*l,(q*l)^3]);
