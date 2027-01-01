\\ Exact rank and local norm checks for 37a1, Q(zeta_977)^+.
\\ No curve database or numerical L-values. Run gp -fq norm_488.gp.
check(ok,what)=if(!ok,print("FAILED ",what);quit(1))
E=ellinit([0,0,1,-1,0]);
check(E.disc==37 && ellglobalred(E)[1]==37 && elllocalred(E,37)[4]==1,"model");
check(ellap(E,2)==-2,"T2 eigenvalue");
f=x^3-4*x+2;
check(polisirreducible(f)&&poldisc(f)==148&&nfdisc(f)==148,"descent field");
check(ellrank(E)[1..2]==[1,1],"rank bounds");
print("Conductor 37, connected fibres, base rank 1");
p=977;g=Mod(3,p);n=(p-1)/2;
check(isprime(p)&&znorder(g)==976,"primitive root");
Q=[3907,5861,7817];
check(prod(i=1,#Q,isprime(Q[i]) && Mod(Q[i],p)^2==1),"split primes");
V=vector(#Q,i,ellcard(E,Q[i]));
check(V==[3892,5940,7735] && gcd(V)==1,"torsion");
print("Reduction point counts at split primes: ",V);
r=ellorder(ellinit(E,17),[0,0]);s=ellorder(ellinit(E,p),[0,0]);
check(r==18 && r==ellcard(E,17) && s==475 && ellcard(E,p)==950 && gcd(n,s)==1,"P");
print("Orders of (0,0) at 17 and 977: ",[r,s]);
M=msinit(37,2,1);B=matker(mshecke(M,2)+2);
check(matsize(B)==[3,1],"plus eigenline");
S=B[,1];
v=vector(2*n,j,mseval(M,S,[lift(g^(j-1))/p,oo]));
check(v[1..n]==v[n+1..2*n],"even");
A=Polrev(v[1..n]);d=gcd(A,x^n-1);
check(poldegree(d)==1 && subst(d,x,1)==0,"all nontrivial twists");
print("GCD over Q: ",d);
print("All ",n-1," nontrivial even twists pass.");
quit(0)
