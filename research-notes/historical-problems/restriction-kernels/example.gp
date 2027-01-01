\\ A fixed biquadratic example. Tested with PARI/GP 2.19.1.
\\ Run as gp -q -f example.gp. Stop on any GP error.
default(strictargs,1);
default(breakloop,0);
setrand(42);
check(b,msg) = if(!b,error(msg))
E=ellinit([0,0,0,-361,-6859]);
A=[1,21,53,1113];
R=[[0,0,2],[1,1,0],[1,1,0],[0,0,0]];
T=vector(4,j,elltwist(E,A[j]));
{
for(j=1,4,
  r=ellrank(T[j],1);
  check(r[1..3]==R[j],"unexpected 2-descent data");
  check(elltors(T[j])[1]==1,"unexpected torsion");
  print("d = ",A[j],", rank bounds and pairing rank = ",r[1..3]);
);
}
f=-7*x^4-32*x^3-120*x^2+104*x+84;
g=-19*x^4-76*x^3-76;
C=ell2cover(E);
check(#C==2,"Selmer dimension");
check(Set([C[1][1],C[2][1]])==Set([f,g]),"cover models differ; compare up to change of variables");
{
for(i=1,2,
  h=C[i][1]; P=C[i][2];
  a=simplify(P[1]*y^2); b=simplify(P[2]*y^3);
  check(b^2-a^3+361*a*h^2+6859*h^3==0,"covering map identity");
  check(poldisc(h)==-2^12*19^6*23,"quartic discriminant");
);
}
check(subst(f,x,0)==4*21,"first point");
check(3^4*subst(g,x,-11/3)==19^2*53,"second point");
check(#polrootsmod(g,7)==0 && (-19)%7!=0,"second label at 7");
check(#polrootsmod(f,53)==0 && (-7)%53!=0,"first label at 53");
check(subst(f,x,0)%7==0 && subst(g,x,8)%53==0,"split readings");
check(!#polrootsmod(x^3-x+1,3),"at 3");
check(#polrootsmod(x^3-x+1,7)==1 && #polrootsmod(x^3-x+1,53)==1,"at 7 and 53");
check(#polrootsmod(x^3-x+1,19)==1,"component action");
check(elllocalred(E,2)[4]==1 && elllocalred(E,23)[4]==1,"odd component orders");
check(elllocalred(E,19)[2]==-1 && elllocalred(E,19)[4]==2,"I0* at 19");
check(ellglobalred(E)[1]==2^2*19^2*23,"conductor");
check(vector(3,j,kronecker(1113,[2,19,23][j]))==[1,1,1],"split bad primes");
check(quaddisc(21)==21 && quaddisc(53)==53 && quaddisc(1113)==1113,"quadratic discriminants");
B=polcompositum(x^2-21,x^2-53)[1];
check(poldegree(B)==4 && nfdisc(B)==1113^2,"biquadratic discriminant");
print("Quartics, points, local readings and local data verified.");
print("Discriminant of the biquadratic field = ",nfdisc(B));
print("PASS. Group deductions use the mathematical argument in the note.");
quit
