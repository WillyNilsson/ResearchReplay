"""Finite exact regressions. These do not construct the separating norms."""
from fractions import Fraction as F
from random import Random
rng = Random(23)
count = 0
for q in (2,3,5,7,11,13,17):
    points = [(1,i,j) for i in range(q) for j in range(q)]
    points += [(0,1,j) for j in range(q)] + [(0,0,1)]
    n,d = len(points),q+1
    assert n == q*q+q+1
    rows = [{j for j,(x,y,z) in enumerate(points) if (a*x+b*y+c*z)%q==0}
            for a,b,c in points]
    assert all(len(r)==d for r in rows)
    assert all(len(r&s)==1 for i,r in enumerate(rows) for s in rows[:i])
    assert all(i in rows[j] for i,r in enumerate(rows) for j in r)
    on,off = (F(1,d)-F(1,n))/2, -F(1,2*n)
    assert d*on+(n-d)*off == 0 and d*on-(n-d)*off <= 1
    assert n*d*on >= F(n,4)
    assert d*on**2+(n-d)*off**2 == F(q,4*d*d)*(1-F(1,n))
    assert on**2+2*(d-1)*on*off+(n-2*d+1)*off**2 == -F(q,4*d*d*n)
    for trial in range(100):
        p,r = ([rng.randrange(12) for _ in points] for _ in range(2))
        a,b = sum(p),sum(r)
        mass = sum(p[i]*sum(r[j] for j in row) for i,row in enumerate(rows))
        assert mass**2 <= a*b*(max(p)*b+max(r)*a)
        count += 1
print('7 projective planes passed incidence and centered Gram checks.')
print(count,'exact weighted incidence checks passed.')
for J in range(1,101):
    assert (2**(6*J+1)-2)//3 + 3 <= 2**(8*J)
    for s in range(3*J+1, 10*J+2):
        assert 3*((s+2)//3+J-2) <= 2*s
        assert 2**(8*J)*F(1,2**(8*J+3)) == F(1,8)
print('Word split, short sum and separation constants checked for J=1 through 100.')
