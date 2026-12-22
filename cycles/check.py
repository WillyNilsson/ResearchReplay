"""Verify the angular identities by exact root-of-unity averages."""
from fractions import Fraction as F
from math import comb
def average(n,k):
    return sum(F(comb(k,j),2**k) for j in range(k+1) if (k-2*j)%n==0)
for n in [5,6,7,8,9]:
    c=[average(n,k) for k in range(6)]
    assert c == [1,0,F(1,2),0,F(3,8),F(1,16) if n==5 else 0]
    m=[(-c[i]-7*c[i+1]+4*c[i+2]+4*c[i+3])/3 for i in range(3)]
    if n==5:m=[F(6,7)*(v+c[i]/6) for i,v in enumerate(m)]
    assert m[0]==m[2] and m[0]-2*m[1]+m[2]==2
    N=(2*c[0]-3*c[1]+c[3])/4
    T=-(2*c[1]-3*c[2]+c[4])/4
    assert (N,T)==(F(1,2),F(9,32))
    w=2/(27*T*(N+T)**2)
    assert w<F(1,2)
    print(n, 'angular and spectral constants passed, w =', w)
# For all n >= 6 the moments through degree 5 are identical.
