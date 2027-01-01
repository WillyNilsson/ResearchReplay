\\ Exact checks for the 571a1 biquadratic classification. Run gp -q -f plane-check.gp
\\ Each x is the abscissa of a rational point on elltwist(E,quaddisc(d)).
\\ Kernels in the first column are encoded as 0=zero, 1=A, 2=B, 3=C, 4=S.
\\ Each row contains three quadratic kernels, the top, then the three parameters.
default(breakloop,0);
default(strictargs,1);
setrand(42);
planeassert(t,s)=if(!t,print("FAILED: ",s);quit(1))
{
coordinates=[
  [-1,[61,69]],
  [-2,[121]],
  [2,[614881/64]],
  [-3,[52]],
  [3,[119607418517653/25552981609]],
  [-5,[]],
  [5,[]],
  [-6,[]],
  [6,[]],
  [-7,[121]],
  [7,[24829716455869818327326131319101/9290137492820254863036892561]],
  [-10,[660]],
  [10,[88833940/62001]],
  [-11,[190,1444/9]],
  [11,[]],
  [-13,[]],
  [-14,[]],
  [-15,[255]],
  [15,[392281770705/183982096]],
  [-17,[4828871662584541/4112082341929]],
  [17,[102781/169]],
  [-21,[]],
  [-22,[615289/169]],
  [-33,[277446572351653/132707932681]],
  [-35,[5320/9]],
  [-39,[6061/9]],
  [41,[1995475/1369]],
  [-46,[3220]],
  [-47,[2539]],
  [-69,[-2139]],
  [-70,[4865,43540/9]],
  [-71,[11029/9]],
  [-73,[422814659892721/76387009924]],
  [77,[1960962318781/179077924]],
  [-85,[-1955]],
  [-91,[6301/4]],
  [-101,[8502311401/1218816]],
  [101,[4150]],
  [-115,[2070,97290/49]],
  [-119,[2053,15589/9]],
  [127,[2482101554809477/63125055009,8380986597627901/122614126569]],
  [-143,[]],
  [-146,[10804,25276344447909738487225/2503180551215315521]],
  [161,[335041/16]],
  [-211,[2532,484456/121]],
  [-213,[1473321/100,2388517/169]],
  [213,[]],
  [-255,[17565/4,70465/16]],
  [271,[338876261881/7387524,759579110426545/19699245316]],
  [309,[63829/4,452579192657544/17581249]],
  [545,[27795,70772065/144]],
  [-673,[641909163233804037/13809971495329]],
  [901,[24173777772634/731432025,108896953757821/147233956]],
  [-1651,[113109/4,712724/25]],
  [-1717,[10804876273/91204,2017578594941/17032129]],
  [-1819,[6156413/196,3798072/121]],
  [-2507,[4570261/100,101147166286/2337841]],
  [-3939,[5504500/81,76415220946/790321]],
  [-4141,[1125745/4,921469157/3721]],
  [-4701,[290629,8862196604145/29789764]],
  [-4711,[735589/9,382365795365395/4770250489]],
  [4711,[]],
  [-5671,[1310001/16,9907232261510885/104573330884]],
  [-10007,[40621]],
  [-20014,[-44639792893477655/46707422161,267521363961/193600]],
  [31631,[45965841982625/620944]],
  [-31639,[560801]],
  [-57181,[4088831185/1024,6393109014306041/631315876]],
  [-94917,[792959077/121]],
  [-161401,[191335068563829/17131321,19043701808019881/556960000]]
];
rows=[
  [[0, 0, 0, 0],[-15, -10, 6]],
  [[0, 0, 0, 1],[-115, -46, 10]],
  [[0, 0, 0, 2],[-115, -69, 15]],
  [[0, 0, 0, 3],[-115, -35, 161]],
  [[0, 0, 0, 4],[-2507, -115, 545]],
  [[0, 0, 1, 1],[-10, -5, 2]],
  [[0, 0, 1, 4],[-70, -35, 2]],
  [[0, 0, 2, 2],[-15, -5, 3]],
  [[0, 0, 2, 4],[-255, -85, 3]],
  [[0, 0, 3, 3],[-35, 5, -7]],
  [[0, 0, 3, 4],[-70, 10, -7]],
  [[0, 0, 4, 4],[-5, 5, -1]],
  [[0, 1, 1, 1],[11, -22, -2]],
  [[0, 1, 1, 4],[-101, -4141, 41]],
  [[0, 1, 2, 4],[-6, 2, -3]],
  [[0, 1, 3, 4],[-14, 2, -7]],
  [[0, 1, 4, 4],[-101, 101, -1]],
  [[0, 2, 2, 2],[11, -33, -3]],
  [[0, 2, 2, 4],[-13, -1651, 127]],
  [[0, 2, 3, 4],[-21, 3, -7]],
  [[0, 2, 4, 4],[213, -213, -1]],
  [[0, 3, 3, 3],[-143, -91, 77]],
  [[0, 3, 3, 4],[-101, -1717, 17]],
  [[0, 3, 4, 4],[4711, -4711, -1]],
  [[0, 4, 4, 4],[11, -11, -1]],
  [[1, 1, 1, 1],[-146, -73, 2]],
  [[1, 1, 1, 4],[-57181, -211, 271]],
  [[1, 1, 2, 4],[-47, 31631, -673]],
  [[1, 1, 3, 4],[-20014, 2, -10007]],
  [[1, 1, 4, 4],[-2, 2, -1]],
  [[1, 2, 2, 4],[101, -3939, -39]],
  [[1, 3, 3, 4],[101, -1717, -17]],
  [[2, 2, 2, 2],[-213, -71, 3]],
  [[2, 2, 2, 4],[-161401, -4701, 309]],
  [[2, 2, 3, 4],[-94917, 3, -31639]],
  [[2, 2, 4, 4],[-3, 3, -1]],
  [[2, 3, 3, 4],[-673, -4711, 7]],
  [[3, 3, 3, 3],[-119, -7, 17]],
  [[3, 3, 3, 4],[-5671, -1819, 901]],
  [[3, 3, 4, 4],[-17, 17, -1]]
];
}
E=ellinit([0,-1,1,-929,-10595]);
F=y^3-2*y^2-3716*y-84758;
K=nfinit(F);
rootK=Mod(y/2,F);
\\ Verify every negative test at a degree-one prime as well.
places=List();
forprime(p=577,1099,foreach(polrootsmod(F,p),r,if(subst(deriv(F),y,r)!=0,listput(places,[p,r]))))
planenonsquare(z)={
 my(T=lift(z),D=denominator(Vec(lift(z))));
 for(i=1,#places,
   my(p=places[i][1],r=places[i][2]);
   if(D%p && kronecker(lift(subst(T,y,r)),p)==-1,return(1))
 );
 0
}
planesquare(z)={
 my(Y);
 if(!nfeltissquare(K,z,&Y),
    planeassert(planenonsquare(z),"degree-one witness for nonsquare");
    return(0)
 );
 planeassert(nfbasistoalg(K,Y)^2==z,"explicit square root");
 1
}
cubic=4*x^3-4*x^2-3716*x-42379;
alpha=190+11*rootK;
beta=69+4*rootK;
planeassert(E.disc==-571 && elldivpol(E,2)==cubic,"original model");
planeassert(subst(cubic,x,rootK)==0 && polisirreducible(F),"cubic root");
planeassert(ellrank(E)[1..3]==[0,0,2],"descent on E");
planeassert(ellcard(E,11)==7 && ellap(E,571)==1,"local checks at 11 and 571");
planeassert(newtonpoly(cubic,2)==[-2/3,-2/3,-2/3],"residual cubic at 2");
planeassert(!planesquare(alpha)&&!planesquare(beta)&&!planesquare(alpha*beta),"independent old labels");
planeassert(lift(Mod(cubic-4*(x-245)*(x-449)^2,571))==0,"factorization at 571");
planeassert(vector(4,i,kronecker([30,478,561,152][i],571))==[1,1,1,1],"residue squares at 571");
planeassert(planesquare(beta*(1444/9+11*rootK)),"beta from -11");
planeassert(planesquare(beta*(119607418517653/25552981609-12*rootK)),"beta from 3");
planeassert(vector(4,i,my(t=2*i-1);(125-50*t-18580*t^2-84758*t^3)%8)==[1,1,1,1],"even dyadic twist");
\\ These checks prove the local exclusions at the only two partial twists.
planeassert(subst(cubic,x,33)%47==0 && subst(deriv(cubic),x,33)%47,"root at 47");
planeassert(kronecker(69+4*33,47)==-1 && 31631%47==0,"beta nonzero at 47");
planeassert(subst(cubic,x,4)%27==0 && subst(deriv(cubic),x,4)%3,"root at 3");
planeassert((190+11*4)%27==18 && 94917%3==0,"alpha nonzero at 3");
\\ Exact square-class products. Nothing here relies on probabilistic signatures.
planeprod(V,m)=prod(i=1,#V,if(bittest(m,i-1),V[i],1))
planespace(V)={
 my(a=0,b=0,c=0,t);
 for(m=0,2^#V-1,
    t=planeprod(V,m);
    if(!a && planesquare(alpha*t),a=1);
    if(!b && planesquare(beta*t),b=1);
    if(!c && planesquare(alpha*beta*t),c=1)
 );
 planeassert(a+b+c!=2,"subspace closure");
 if(a+b+c==3,4,a+2*b+3*c)
}
partialtwist(d)=d==31631 || d==-94917
planelabels(d,X)={
 my(D=quaddisc(d),T=elltwist(E,D),V=vector(#X,i,X[i]-D*rootK));
 planeassert(d!=1 && d!=0 && issquarefree(d),Str("squareclass ",d));
 planeassert(elldivpol(T,2)==D^3*subst(cubic,x,x/D),Str("twist model ",d));
 for(i=1,#X,
   my(Y=ellordinate(T,X[i]));
   planeassert(#Y==2 && (type(Y[1])=="t_INT" || type(Y[1])=="t_FRAC") && ellisoncurve(T,[X[i],Y[1]]),Str("rational point ",d));
 );
 for(m=1,2^#V-1,
   planeassert(!planesquare(planeprod(V,m)),Str("point label dependence ",d))
 );
 if(!partialtwist(d),
    my(R=ellrank(T,0));
    planeassert(R[2]==#X,Str("rank upper bound ",d," ",R[1..3])),
    planeassert(planespace(V)==if(d==31631,1,2),Str("partial twist ",d))
 );
 V
}
g1(x,z)=-11*x^4+68*x^3*z-52*x^2*z^2-164*x*z^3-64*z^4
g2(x,z)=-4*x^4-60*x^3*z-232*x^2*z^2-52*x*z^3-3*z^4
planesum(a,b)=if(a==0,b,if(b==0 || a==b,a,4))
forbidden(a,b,c)=a*b*c!=0&&planesum(a,b)==4&&planesum(a,c)==4&&planesum(b,c)==4
{
 labels=Map();kernels=Map();np=0;
 for(i=1,#coordinates,
   d=coordinates[i][1];X=coordinates[i][2];
   planeassert(!mapisdefined(labels,d),"repeated twist data");
   V=planelabels(d,X);np+=#V;
   mapput(labels,d,V);mapput(kernels,d,planespace(V))
 );
 planeassert(mapget(kernels,-1)==4 && mapget(kernels,-11)==4,"initial twists");
 planeassert(g1(-2,3)==-8 && g2(0,1)==-3,"Fisher quartics");
 planeassert(mapget(kernels,-2)==1 && mapget(kernels,-3)==2,"Fisher labels");
 U=concat(concat(mapget(labels,-2507),mapget(labels,-115)),mapget(labels,545));
 planeassert(planesquare(alpha*planeprod(U,46))&&planesquare(beta*planeprod(U,27)),"000 to S identities");
 print(#labels," twists and ",np," rational abscissae checked. Two twists use local exclusions.");
 tested=List();
 for(i=1,#rows,
   row=rows[i][1];params=rows[i][2];
   planeassert(#Set(params)==3 && issquare(prod(j=1,3,params[j])),Str("field data ",params));
   U=[];
   for(j=1,3,
     d=params[j];
     planeassert(mapget(kernels,d)==row[j],Str("quadratic mismatch ",params," at ",d));
     if(partialtwist(d),planeassert(row[4]==4,"incomplete data in proper top"));
     U=concat(U,mapget(labels,d));
   );
   planeassert(planespace(U)==row[4],Str("top mismatch ",params));
   listput(tested,row);
   print(row,"  ",params)
 );
 expected=List();allowedCount=0;orderedTotal=0;orderedGood=0;
 for(a=0,4,for(b=a,4,for(c=b,4,
   mult=if(a==c,1,if(a==b || b==c,3,6));
   oldsum=planesum(a,planesum(b,c));
   if(!forbidden(a,b,c),allowedCount+=mult);
   for(t=0,4,
     if(planesum(oldsum,t)!=t,next);
     orderedTotal+=mult;
     if(!forbidden(a,b,c),listput(expected,[a,b,c,t]);orderedGood+=mult)
   )
 )));
 planeassert(Set(tested)==Set(expected) && #tested==#expected,"table completeness");
 planeassert([allowedCount,orderedTotal,orderedGood,#expected]==[91,150,116,40],"counts");
 print("PASS. 91 of 125 ordered triples, 116 of 150 ordered diagrams, 40 rows modulo field permutations.");
}
quit
