\\ Run with gp -q -f check_global.gp in PARI/GP.
\\ Entries have the form [a, s, trace of j, field discriminant, conductor norm].
checkglobal(a,s) =
{
  my(c=1728, t=(a^3+c^2-s^4)/c, K, j, E, N);
  if (denominator(t)!=1||gcd(a,s^4-c^2)!=1||gcd(s,a^3-c^2)!=1||
      gcd(a*s,6)!=1||issquare(t^2-4*a^3), error("input conditions failed"));
  K=nfinit(z^2-t*z+a^3);
  j=Mod(z,K.pol);
  E=ellinit([1,0,0,36/j,-1/j+3456/j^2],K);
  N=idealnorm(K,ellglobalred(E)[1]);
  if (E.j!=j||N!=1, error("Unexpected invariant"));
  print([a,s,t,K.disc,N])
}
checkglobal(3457,1)
checkglobal(5185,1)
for (i=1,4, m=[-7,1,-5,-13][i];checkglobal(m^4+96*m,m^3+72))
quit
