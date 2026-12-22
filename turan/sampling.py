"""Finite checks for the without-replacement estimate and sampling error."""
from fractions import Fraction as F
def choose2(n): return n*(n-1)//2
for m in range(2,81):
    for l in range(1,m+1):
        frac=F(l,m)
        pair=F(choose2(l),choose2(m))
        assert pair<=frac**2 and pair*frac<=frac**3
        assert 3*choose2(m)*(frac**2-pair)<=F(3*l,2)
print("3239 without-replacement bounds passed")
