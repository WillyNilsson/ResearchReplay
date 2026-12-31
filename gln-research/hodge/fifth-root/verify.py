#!/usr/bin/env python3
"""Exact finite checks for the fifth-cyclotomic manuscript.

Requires Python 3.10+ and SymPy. This does not verify arguments in Hodge
theory or algebraic geometry. All polynomial tests are identities over Q.
"""

from itertools import product
from math import gcd

from sympy import Poly, cancel, diff, discriminant, expand, resultant, symbols, together


def zero(expr):
    remainder = cancel(expr)
    assert remainder == 0, remainder


def slots():
    def sig(m, e, j):
        assert all(j * x % m for x in e)
        s, r = divmod(sum(j * x % m for x in e), m)
        assert not r
        return len(e) - 1 - s

    prim = [j for j in range(30) if gcd(j, 30) == 1]
    fifth = {r: sig(5, [1, 1, 1, 2], r) for r in range(1, 5)}
    thirty = {j: sig(30, [4, 5, 5, 16], j) for j in prim}
    assert list(fifth.values()) == [2, 1, 1, 0]
    assert list(thirty.values()) == [2, 1, 0, 1, 1, 2, 1, 0]
    assert {(3 * j % 10, j % 6) for j in prim} == set(product([1, 3, 7, 9], [1, 5]))
    for j in prim:
        assert (3 * 19 * j % 10, 19 * j % 6) == (-3 * j % 10, j % 6)
        assert thirty[j] == thirty[19 * j % 30]
        k = 7 * j % 30
        assert (thirty[j] == 1) != (thirty[k] == 1)
        assert (2 in (thirty[j], thirty[k])) == (j % 6 == 1)
        if thirty[j] != 1:
            assert {a * k % 30 for a in [1, 19, -1, -19]} == {7, 13, 17, 23}
    for s, r in product([2, 3], range(1, 5)):
        k = s * r % 5
        assert (fifth[r] == 1) != (fifth[k] == 1)
        assert (2 in (fifth[r], fifth[k])) == (r == 1 or k == 1)
        assert pow(s, -1, 5) == 5 - s
    # Degree of the quotient and the three characters of its generators.
    G = [(r, s, c) for r, s, c in product(range(30), range(30), range(6))
         if (r + 7 * s - 5 * c) % 30 == 0]
    assert len(G) == 180
    for v, multiplier in [((24, 48, 0), 24), ((20, 20, 20), 20), ((15, 15, 15), 15)]:
        assert all((a - multiplier * b) % 30 == 0 for a, b in zip(v, (1, 7, -5)))
    print("Primitive signatures, matching, reciprocal involution and pencil characters verified.")


def arithmetic():
    z = symbols("z")
    phi = z**4 + z**3 + z**2 + z + 1
    assert abs(resultant(phi, z-z**4, z)) == 5
    assert discriminant(phi, z) == 125
    print("Cyclotomic norm and discriminant verified.")


def bridge_five():
    x, s, u, rho, T, e, A, B, D = symbols("x s u rho T e A B D")
    a = 3*rho-rho**3
    F = ((x+rho)**3-3*(x+rho)+a-u*((s*x)**3-3*s*x))/x
    e2 = 12-3*rho**2
    vals = {A:12*u**2, B:12*u*(rho**2-1), D:-12*u}
    zero(discriminant(cancel(F), x) - (A*s**4+B*s**3+D*s+e2).subs(vals))
    w = (T*s**2-D*s-2*e**2)/(2*e)
    Q = cancel(4*e**2*(w**2-A*s**4-B*s**3-D*s-e**2)/s**2)
    J = ((T**2-4*e**2*A)*s-D*T-2*e**2*B)/(2*e)
    Weier = T**3+(B*D-4*A*e**2)*T+A*D**2+B**2*e**2
    zero(4*e**2*(J**2-Weier)-(T**2-4*e**2*A)*Q)
    zero(Weier.subs(vals).subs(e**2,e2) -
         (T**3-432*u**2*T+432*u**2*(4-a**2+4*u**2)))
    X, beta, z = symbols("X beta z")
    scaled = ((12*u*X)**3-432*u**2*12*u*X+432*u**2*(4*beta**2+4*u**2))/(12*u)**3
    Dickson = [2, z+1/z]
    for _ in range(2, 11):
        Dickson.append(expand((z+1/z)*Dickson[-1]-Dickson[-2]))
    zero(Dickson[10]-(z**10+z**-10))
    zero(scaled.subs(u,beta*z**10)-(X**3-3*X+beta*Dickson[10]))
    print("Plane cubic, quartic discriminant, Weierstrass transform and Dickson scaling verified.")


def bridge_thirty():
    A, B, h, t, v, g, sigma = symbols("A B h t v g sigma")
    # A=(x1/x2)^10, B=x2^10, h=v1^6/v2^6, t'=-1.
    Q = (h-A)*B**2+(1+t)*B-h-t/A
    f1 = A*B+t/(A*B)-(1+t)
    f2 = B-1/B
    w = 2*(h-A)*B+1+t
    zero(B*(h*f2-f1)-Q)
    zero((A*B-t/(A*B))-h*(B+1/B)+w-Q/B)
    zero(w**2-4*(h-A)*Q-discriminant(Q,B))
    # v^2=-t, c0^10=-v, g=gamma^10, h=(1-t)*sigma^6/2.
    disc = (discriminant(Q,B)/(1-t)**2).subs(
        {A:-v*g, h:(1-t)*sigma**6/2}).subs(t,-v**2)
    zero(disc-(sigma**12+1+2*v/(1+v**2)*(g+1/g)*sigma**6))
    zero((sigma**2+sigma**-2)**3-3*(sigma**2+sigma**-2)-sigma**6-sigma**-6)
    x1, x2, v1, v2, c, d = symbols("x1 x2 v1 v2 c d")
    gamma = x1/(c*x2)
    S = v1/(d*v2)
    # Wedge dq and dX by logarithmic differentiation, then divide by Y.
    pulled = (10*(t-1)*(gamma-1/gamma)*(S**2-S**-2)*S**3 /
              (3*x1*x2*v1**6))
    target = (10*(t-1)/(3*c*d)*(1/x2**2-c**2/x1**2)*
              (d**-4/(v1*v2**5)-1/(v1**5*v2)))
    zero(pulled-target)
    # Differentiate q and X directly in the original coordinates and
    # reduce the numerator of dq wedge dX - Y * target modulo both
    # equations, using monic relations in v1,v2. No log expansion or
    # previous differential identity is used in this second calculation.
    q = gamma + 1/gamma
    X = S**2 + S**-2
    P1 = x1**10+t*x1**-10-(1+t)
    P2 = x2**10-x2**-10
    W = 2*((v1/v2)**6-(x1/x2)**10)*x2**10 + 1 + t
    Y = W/((1-t)*S**3)

    def derivative(expr, x, v_i, p_i):
        return diff(expr,x) + diff(expr,v_i)*diff(p_i,x)/(6*v_i**5)

    jac = (diff(q,x1)*derivative(X,x2,v2,P2) -
           diff(q,x2)*derivative(X,x1,v1,P1))
    top = together(jac - Y*target).as_numer_denom()[0]
    for v_i, p_i in [(v1,P1),(v2,P2)]:
        top = Poly(top, v_i, domain="EX").rem(Poly(v_i**6-p_i,v_i,domain="EX")).as_expr()
    zero(top)
    print("Degree-thirty discriminant, Dickson map and differential verified.")


def pencil():
    A, B, t, u, r, x1, x2, P1, P2, y1, y2 = symbols("A B t u r x1 x2 P1 P2 y1 y2")
    for x, y, p in ((x1, y1, P1), (x2, y2, P2)):
        for radical, index, expect in (
            (y**24/(x**3*p**4), 5, x),
            (y**10/(x*p**2), 3, x/p),
            (y**15/(x**2*p**2), 2, p),
        ):
            zero((radical**index).subs(y**30,x**4*p**5)-expect)
    x1, x2 = A/B**2, A**2*B
    zero(x1*x2**2-A**5)
    V = x1*x2
    P = (x1-1)*(x1-t)*(x2-1)*(x2-u)
    X3 = (A**4*P/V**2)**3*(V**2*r/P**2)
    Y2 = (A**6/V**2)**2*P*(r+1)
    zero(Y2-X3-(A-B**2)*(A-t*B**2)*(A**2*B-1)*(A**2*B-u))
    print("Rational elliptic surface pencil substitutions verified.")


def degree_count(bound=12):
    total = 0
    for C0, D0 in product(range(bound+1), repeat=2):
        for u0, v0 in product(range(-bound,bound+1), repeat=2):
            if (u0-C0-v0+D0) % 2:
                continue
            C,D,u,v = (C0,D0,u0,v0) if C0>=D0 else (D0,C0,v0,u0)
            w = max(D+abs(u), C+abs(v))
            m = w-C
            assert m == max(abs(v),abs(u)-C+D)
            assert m >= 0 and (m-v) % 2 == 0
            c = min(range(-C+D,C-D+1,2), key=lambda x: abs(u-x))
            assert abs(u-c) <= m and (u-c-m)%2 == 0
            total += 1
    print(f"Degree formula checked on {total} admissible signed inputs of size at most {bound}.")


if __name__ == "__main__":
    arithmetic()
    slots()
    bridge_five()
    bridge_thirty()
    pencil()
    degree_count()
