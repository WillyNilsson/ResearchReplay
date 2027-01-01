\\ Additional exact data for the degree-eight comparison for 571a1.
\\ Run gp -fq rank-three.gp.  No hypothesis on BSD or Sha finiteness.
default(breakloop,0);
default(strictargs,1);
setrand(42);
check8(ok,s)=if(!ok,print("FAILED ",s);quit(1))
E=ellinit([0,-1,1,-929,-10595]);
F=y^3-2*y^2-3716*y-84758;
K=nfinit(F);
theta8=Mod(y/2,F);
A=190+11*theta8;
B=69+4*theta8;
t=3451;
u=Mod(z,z^2-t);
check8(E.disc==-571 && ellglobalred(E)[1]==571 && ellap(E,2)==0,"curve");
check8(polisirreducible(F)&&!nfeltissquare(K,A)&&!nfeltissquare(K,B)&&!nfeltissquare(K,A*B),"labels");
xs=Map();
mapput(xs,-17,4828871662584541/4112082341929);
mapput(xs,-203,321661/4);
mapput(xs,-1099,3403576/361);
mapput(xs,-77401,1769511693509937312438695293/331032445907799179041);
mapput(xs,-1351,11292733/484);
mapput(xs,-95149,171988385954592733/26171797729);
ordinates(d)={
 my(D=quaddisc(d),T=elltwist(E,D),X=mapget(xs,d),Y,r,h);
 check8(issquarefree(d) && d<0,"negative parameter");
 check8(elldivpol(T,2)==D^3*subst(elldivpol(E,2),x,x/D),"twist");
 check8(issquare(X^3-D*X^2-929*D^2*X-42379*D^3/4,&Y)&&Y!=0,"point");
 check8(nfeltissquare(K,(X-D*theta8)*A*B,&h)&&nfbasistoalg(K,h)^2==(X-D*theta8)*A*B,"point class");
 r=ellrank(T,0);
 check8(r[2]+r[3]==1,Str("2-Selmer dimension ",d));
 print("Twist ",d," has Selmer dimension 1 and point label C");
 [X/D,abs(Y)/(D*d*sqrtint(D/d))]
}
half8(d,e,p,Z)={
 my(P=ordinates(d),Q=ordinates(e),a=P[1],b=Q[1],h=P[2],j=Q[2],c,g);
 check8(d*e==p^2*t && a!=b,"pair");
 c=(d*h^2+e*j^2-2*p*u*h*j)/(a-b)^2+1-a-b;
 g=Z^3-Z^2-929*Z-42379/4;
 check8(g!=0 && (3*Z^2-2*Z-929)^2==4*g*(c-1+2*Z),"doubling");
 [polcoef(lift(Z),0,z)-theta8,polcoef(lift(Z),1,z)]
}
Z0=half8(-17,-203,1,-3869134957/233998209+(2027827/467996418)*u);
Z1=half8(-1099,-77401,157,(-210185341161481+345691644349*u)/13244617591357);
Z2=half8(-1351,-95149,193,149/121+1337*u/4246);
checkroot(p,w,h,r,s)={
 my(a=119*p*h*(Z0[1]*w[1]+t*Z0[2]*w[2]),b=119*p*h*(Z0[1]*w[2]+Z0[2]*w[1]));
 r=Mod(r,F);s=Mod(s,F);
 check8(r^2+t*s^2==a && 2*r*s==b,"square identity");
 print("Half-sum square identity passed for p = ",p)
}
checkroot(157,Z1,1,(6*563495025160011+2*25473458452687*y-1361386821053*y^2)/17771993412,(-6*9472942666029-4*211389805231*y+23143713415*y^2)/17771993412);
checkroot(193,Z2,A,(6*12394277329+2*485029601*y-34200719*y^2)/673068,(6*258134607+2*15423011*y-4*101093*y^2)/673068);
M=msinit(571,2,1);
V=matker(mshecke(M,2));
check8(matsize(V)==[48,1],"eigenline");
sym=V[,1];z0=mseval(M,sym,[0,oo]);check8(z0!=0,"base symbol");
ratio(d)={
 my(m=quaddisc(d));
 check8(d>0 && issquarefree(d) && gcd(571,m)==1,"positive parameter");
 sum(i=1,m-1,kronecker(m,i)*mseval(M,sym,[i/m,oo]))/z0
}
ds=[3451,119*157,29*157,119*193,29*193];
primes8=[7,17,29,157,193];
check8(vector(5,i,#polrootsmod(F,primes8[i]))==[1,1,0,0,0],"residual types");
all8=concat([-17,-203,-1099,-1351,-77401,-95149],ds);
check8(vector(11,i,kronecker(all8[i],571))==vector(11,i,1),"split at 571");
pair8=vector(5,i,ellrank(elltwist(E,quaddisc(ds[i])),0)[2..3]);
check8(pair8==[[2,0],[2,0],[0,2],[0,2],[0,2]],"pairing ranks");
print("Residual types and splitting passed. Positive (r2,s) pairs ",pair8);
ratios=vector(#ds,i,ratio(ds[i]));
check8(ratios==[144,64,25,196,9],"symbols");
print("Positive parameters ",ds);
print("Twisted modular-symbol ratios ",ratios);
print("Degree-eight arithmetic checks passed.");
quit
