\\ Run with gp -fq conditions.gp in the paper directory.
\\ Five separate 2-descent checks. No external curve database is needed.
assertion(ok,s)=if(!ok,print("FAILED ",s);quit(1))
setrand(13012027);
models=[[0,-1,1,-929,-10595],[0,0,0,-3*119^2,-119^3],[0,28,0,1,0],[0,364,0,-365,0],[0,0,0,0,123]];
names=["S3","C3","C2","trivial","CM before base change"];
conductors=[571,18352656,12480,2137440,6535728];
orders=[1,1,2,4,1];
{
 for(j=1,#models,
   E=ellinit(models[j]);
   f=4*x^3+E.b2*x^2+2*E.b4*x+E.b6;
   assertion(poldisc(f)==16*E.disc,"discriminant");
   fac=factor(f);
   assertion(2^min(matsize(fac)[1]-1,2)==orders[j],"two-torsion");
   assertion(issquare(poldisc(f))==(j==2||j==4),"alternating image");
   assertion(ellglobalred(E)[1]==conductors[j],"conductor");
   r=ellrank(E);
   assertion(r[1..3]==[0,0,2],"rank and elementary Sha quotient");
   print(names[j],": conductor ",conductors[j],", order of E[2](Q) ", orders[j],", ellrank ",r[1..3]);
 )
}
E=ellinit(models[4]);
assertion(ellap(E,3)==1&&ellap(E,5)==1,"split multiplicative");
assertion(-365%3==1&&-365%5==0&&issquare(Mod(-1,5)),"two distinct local lines");
assertion(polsturm(x^2+28*x+1)==2 && !issquare(28^2-4),"real irrational roots");
assertion(polisirreducible(x^3+123)&&issquare(poldisc(x^3+123)/(-3)),"CM splitting field");
assertion((x^3+123)*(x^3-8*123)^2-(x^3+4*123)^3==-27*123*x^6,"3-isogeny identity");
print("All comparisons passed.");
