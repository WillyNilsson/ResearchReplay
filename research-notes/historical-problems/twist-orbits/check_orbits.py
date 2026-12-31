"""Exact checks for the two families at the end of orbits.tex.

Requires Python 3 and SymPy. This exercises the constructions, not the
conjectural height estimate or the infinite families in the proof.
"""
from sympy import Poly, QQ, Rational as R, cancel, fraction, symbols

X, t = symbols("X t")


def check(f, maps, qsq, g, deg2=True, extra=0):
    f = Poly(f, X, domain=QQ)
    assert f.is_sqf and f.degree() in (2*g+1, 2*g+2)
    def pol(z):
        return Poly(z, t, domain=QQ)

    def evaluate(z):
        a,b = map(pol, fraction(cancel(z)))
        return sum(c*a**i*b**(f.degree()-i)
                   for (i,),c in f.terms()), b**f.degree()
    raw = [evaluate(z) for z in maps]
    u,v = raw[0]
    for (r,w),q in zip(raw[1:],qsq):
        c,e = map(pol, fraction(cancel(q)))
        assert (u*w*e**2-r*v*c**2).is_zero
        if deg2:
            assert max(c.degree(),e.degree()) == 2
    # In a rational squareclass multiply numerator by denominator.
    h = u*v
    _, factors = h.sqf_list()
    b = sum(H.degree() for H, e in factors if e % 2)
    assert b + b % 2 == 4*g + extra  # include infinity when its order is odd
    first = maps[0]
    others = maps[1:]
    # Check that each projection has degree two.
    for z in [first, *others]:
        assert max(Poly(a, t).degree() for a in fraction(cancel(z))) == 2


def pairs():
    h = X*(1-X)*(1-2*X)**2
    x, y = 1/(1+t**2), (t+1)**2/(2*(1+t**2))
    f = X*(1-X)
    c = h.subs(X, x.subs(t,2))
    for a in (2,-2,R(1,2),-R(1,2)):
        assert h.subs(X, x.subs(t,a)) == c
    for s in range(1,6):
        f *= (c if s == 1 else R(1,100+s)) - h
        check(f, [x, y], [2*t/(t**2-1)], 2*s)
        print("pair, genus", 2*s)


def odd_pairs():
    c = R(1,2)
    x, y = (1-c*t*t)/(1+c*t*t), (1+c*t*t)/(2*t)
    f = (X*X-1)*(X*X-c)
    for h in range(1,4):
        r = x.subs(t,h+2)**2
        a = r
        for _ in range(4):
            f *= X**2-a
            a = c/(1-a)
        assert r == a
        if h % 2:
            g = 1+4*h
            q = c**((g+3)//4)*(2*t/(1+c*t*t))**(g+2)/x
            check(f, [x,y], [q], g, deg2=False)
            print("pair, genus", g)


def triples():
    phi = X**3-3*X
    x = 2-3/(t*t+t+1)
    y = -1-3*t/(t*t+t+1)
    z = cancel(-x-y)
    assert cancel(x*x+x*y+y*y-3) == 0
    assert len({a.subs(t,2) for a in [x,y,z]}) == 3
    c = phi.subs(X,x.subs(t,2))
    f = 4-X**2
    for j in range(1,7):
        f *= phi - (c if j == 1 else R(1,10+j))
        g = (3*j+1)//2
        check(f, [x,y,z], [(y-z)/(z-x),(y-z)/(x-y)], g)
        print("triple, genus", g)


def exact_triples():
    # The same rational triple, with precisely one critical value marked.
    phi = X**3-3*X
    x = 2-3/(t*t+t+1)
    y = -1-3*t/(t*t+t+1)
    z = cancel(-x-y)
    c = phi.subs(X,x.subs(t,2))
    def ratios(d):
        a,b,u = R(11,7), R(-13,7), R(2,7)
        v = (a-u)*(b-d)/((a-d)*(b-u))
        return {v,1/v,1-v,1/(1-v),(v-1)/v,v/(v-1)}
    assert ratios(2).isdisjoint(ratios(-2))
    f = (2-X)*(phi-c)
    for j in range(2,8):
        v = phi-R(1,5*(11+j))
        assert Poly(v,X).is_irreducible
        f *= v
        if j%2:
            g = (3*j-1)//2
            check(f, [x,y,z], [(y+1)/(x+1),(z+1)/(x+1)], g, deg2=False, extra=2)
            print("triple, genus", g)


if __name__ == "__main__":
    pairs()
    odd_pairs()
    triples()
    exact_triples()
    print("All checks passed.")
