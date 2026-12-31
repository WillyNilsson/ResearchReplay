\\ Run with gp -q -f check_conductor.gp in PARI/GP.
\\ Reconstruct each curve and independently compute its global conductor.

checkcurve(r,n,u,v) =
{
  my(d=core(r^3-1728), s=sqrtint((r^3-1728)/d), m=d*n);
  my(K=nfinit(b^2-m), a=Mod(b,K.pol), w=n*u+v*a);
  my(c4=r*n*w^2, c6=s*n*a*w^3, E, N);
  if (lift(polcoef(lift(c6),0)) % 4 == 1, c6 = -c6);
  E = ellinit([-c4/48,-c6/864],K);
  N = idealnorm(K,ellglobalred(E)[1]);
  if (E.j != r^3 || N != 1 || K.disc != 4*m, error("Unexpected invariant"));
  print([r^3,K.disc,N])
}
for (i=1,4, r=[23,-25,-177,471][i]; checkcurve(r,1,(core(r^3-1728)+1)/2,1))
checkcurve(23,1609,432,5)
checkcurve(-25,1009,12,5)
checkcurve(-177,673,36,23)
checkcurve(471,433,216,11)
quit
