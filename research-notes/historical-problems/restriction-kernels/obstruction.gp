\\ Run with gp -fq obstruction.gp.  No curve database is used.
check(t,s)=if(!t,print("FAILED ",s);quit(1))
quarticform(g,a,b)=sum(j=0,4,polcoef(g,j)*a^j*b^(4-j))
E=ellinit([0,-1,1,-929,-10595]);
g1=-11*x^4+68*x^3-52*x^2-164*x-64;
g2=-4*x^4-60*x^3-232*x^2-52*x-3;
g3=-31*x^4-78*x^3+32*x^2+102*x-53;
gs=[g1,g2,g3];
check(E.disc==-571 && ellglobalred(E)[1]==571,"discriminant and conductor")
check(ellrank(E)==[0,0,2,[]],"independent two-descent on Fisher example")
f=elldivpol(E,2);
check(poldisc(f)==-16*571 && polisirreducible(f),"S3")
check(newtonpoly(f,2)==[-2/3,-2/3,-2/3],"no local rational 2-torsion")
check(ellcard(E,2)==3,"supersingular reduction")
check(lift(Mod(subst(g1,x,16*x)/64,2))==x+1,"g1 Hensel at 2")
check(vector(4,j,lift(Mod(quarticform(g2,1,2*(j-1))/4,8)))==[7,5,3,1],"g2 dyadic twists")
S=[80,153,472];
{
 for(j=1,3,
   check(subst(gs[j],x,S[j])%571==0,"root at 571");
   check(subst(deriv(gs[j]),x,S[j])%571!=0,"simple root at 571")
 );
}
print("571.b1 arithmetic, S3, local quartic tests passed.");
{
 for(j=1,2,
   q=[11,569][j];
   check(isprime(q) && kronecker(q,571)==1,"split at 571");
   check(ellcard(E,q)%2==1,"Frobenius of order three");
   print("q = ",q,"   #E(Fq) = ",ellcard(E,q),"   (q/571) = ",kronecker(q,571))
 );
}
\\ Each row gives the discriminant parameter d and two different
\\ indices j followed by a,z,m, certifying g_j(a,z) = d*m^2.
W=[[-1,1,0,1,8,2,1,0,2],[-11,1,1,0,1,2,-8,1,3],[-569,1,-2800,4323,54736,3,-1026,32117,324244003],[-6259,1,736,187,1304,3,-47,31,62],[-31,1,-1,1,1,2,-7,1,1],[-229,1,-20,31,4,2,-1,4,2],[-559,1,5,1,1,2,29,3,127],[-128011,1,-197,296,73,2,-37,54,62]];
{
 for(i=1,#W,
   V=W[i];d=V[1];
   check(issquarefree(d) && V[2]!=V[6],"independent quartics");
   for(j=0,1,
     a=V[2+4*j];u=V[3+4*j];z=V[4+4*j];m=V[5+4*j];
     check(quarticform(gs[a],u,z)==d*m^2,"bad quartic witness")
   );
   print("d = ",d,"   both witnesses verified")
 );
}
check(quarticform(g2,-365159,283192)==-569*48032704782^2,"extra g2 witness at -569")
check(quarticform(g2,-2774,2357)==-6259*923653^2,"extra g2 witness at -6259")
{
 for(i=1,4,
   d=[11,569,6259,31][i];
   check(ellrank(elltwist(E,quaddisc(d)))==[0,0,2,[]],"independent positive-twist descent");
 );
}
print("Positive-twist descents verified.");
\\ The cubic field in the unramified example, using an exact Hecke eigenline.
p=7687; g=Mod(6,p); f=polsubcyclo(p,3); b=bnfinit(f);
check(isprime(p) && znorder(g)==7686,"cyclotomic parameter")
check(f==x^3+x^2-2562*x-48969,"cubic defining polynomial")
check(b.cyc==[2,2,2,2] && bnfcertify(b)==1,"cubic class group")
M=msinit(571,2,1);B=matker(mshecke(M,2));
check(matsize(B)==[48,1],"one-dimensional plus eigenspace")
s=B[,1];z=mseval(M,s,[0,oo]);check(z!=0,"central value")
t=[0,0,0];
for(j=0,p-2,t[1+j%3]+=mseval(M,s,[lift(g^j)/p,oo]))
check(t/z==[87,-232,87],"cubic twists")
print("Certified class group ",b.cyc,"   modular-symbol ratios ",t/z);
print("All obstruction-example checks passed.");
