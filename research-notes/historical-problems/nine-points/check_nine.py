"""Exact finite checks for Nine independent points on quadratic twists.

Python 3.10+ and SymPy. The checks use the equations in the paper.
They verify arithmetic input data and examples, not the height arguments.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
from sympy import Poly, QQ, Symbol, cancel, factorint

X = Symbol("X")
fish = (1, 0, 0, -210121912561076041141788727170,
        37072777483029442821111037453964917510678212)
T = (277805513426364, -373688671662118340682)
pts = [(264624185910084, 161163173132978478),
       (278107166057028, 382329690016779874446),
       (256715819708964, 222495334012116159918),
       (Q(165670235424549856, 729), Q(20245451211609092105369194, 19683))]
demo = (13, 84, 84, 0, 0)


def field(x, p):
    x = Q(x)
    return x if not p else x.numerator * pow(x.denominator, -1, p) % p


def check(E, P):
    a, b, c, d, e = E
    x, y = P
    assert y*y + (a*x + c)*y == x**3 + b*x*x + d*x + e


def add(E, P, R, p=None):
    if P is None or R is None:
        S = R if P is None else P
        return None if S is None else tuple(field(z, p) for z in S)
    a, b, c, d, _ = E
    x, y = (field(z, p) for z in P)
    u, v = (field(z, p) for z in R)
    if x == u:
        if field(y+v+a*x+c, p) == 0:
            return None
        slope = field(Q(3*x*x+2*b*x+d-a*y, 2*y+a*x+c), p)
    else:
        slope = field(Q(y-v, x-u), p)
    x3 = field(slope*slope+a*slope-b-x-u, p)
    return x3, field(slope*(x-x3)-a*x3-c-y, p)


def mul(E, P, n, p=None):
    R = None
    while n:
        if n & 1:
            R = add(E, P, R, p)
        P = add(E, P, P, p)
        n //= 2
    return R


def size(E, p):
    a, b, c, d, e = E
    # Complete the square in the ordinate.
    cubic = Poly((a*X+c)**2 + 4*(X**3 + b*X**2 + d*X + e), X)
    assert cubic.discriminant() % p
    squares = [pow(y, 2, p) for y in range(p)]
    return 1 + sum(squares.count(int(cubic.eval(x)) % p) for x in range(p))


def trace(E, tors):
    """Compute N and B in (1) by pairing the two opposite translates."""
    a, b, c, d, e = E
    check(E, tors)
    assert mul(E, tors, 9) is None and mul(E, tors, 3) is not None
    F = Poly(X**3+b*X**2+d*X+e+(a*X+c)**2/4, X, domain=QQ)
    N, B = X, 1
    for j in range(1, 5):
        t = mul(E, tors, j)[0]
        N += (2*(F.as_expr()+F.eval(t))/(X-t)**2
              - 2*(X+t+b+Q(a*a, 4)))
        B *= (X-t)**2
    N = Poly(cancel(N*B), X, domain=QQ)
    B = Poly(B, X, domain=QQ)
    assert N.degree() == 9 and N.LC() == 1 and N.gcd(B).degree() == 0
    return N, B


def check_series(E, tors, P, m):
    check(E, P)
    N, B = trace(E, tors)
    f = Poly(1, X, domain=QQ)
    for j in range(1, m+1):
        f *= N**2 + j*B**2
    assert f.degree() == 18*m and f.is_sqf
    xs = [add(E, P, mul(E, tors, j))[0] for j in range(9)]
    assert len(set(xs)) == 9
    U = sum(xs)
    R = 1
    for j in range(1, m+1):
        R *= U**2+j
    for x in xs:
        assert N.eval(x) == U*B.eval(x)
        assert f.eval(x) == R*B.eval(x)**(2*m)
    return f, xs, R


def inputs():
    for P in pts + [T]:
        check(fish, P)
    assert [mul(fish, T, j)[0] for j in (2, 3, 4)] == [
        264708943136484, 265488709619364, 497030711756964]
    assert [size(fish, p) for p in (37, 47)] == [27, 45]
    rows = []
    for p, n in [(13, 18), (19, 18), (131, 126), (257, 270)]:
        assert size(fish, p) == n
        rows.append([int(mul(fish, P, n//2, p) is not None) for P in pts])
    assert rows == [[1,1,1,1], [1,0,1,0], [0,0,0,1], [1,1,0,1]]
    assert all(any(sum(x*y for x,y in zip(row, v)) % 2 for row in rows)
               for v in product(range(2), repeat=4) if any(v))
    print("Fisher data, group orders and four independent reduction rows checked.")
    for m in (1, 2, 3):
        for P in pts:
            check_series(fish, T, P, m)
    print("Twelve Fisher fibers checked in genera 8, 17 and 26.")


def transvectant(a, b, j, p):
    """Unnormalized j-th transvectant, coefficients in increasing x-degree."""
    m, n = len(a)-1, len(b)-1
    assert 0 <= j <= min(m, n) < p
    def falling(x, u):
        return factorial(x) // factorial(x-u)
    out = [0]*(m+n-2*j+1)
    for h in range(j+1):
        scale = (-1)**h*comb(j, h)
        for i in range(j-h, m-h+1):
            v = a[i] * scale * falling(i, j-h)*falling(m-i, h)
            for k in range(h, n-j+h+1):
                out[i+k-j] += v*b[k]*falling(k, h)*falling(n-k, j-h)
    return [v % p for v in out]


def triples(f, p, kl):
    coeff = [field(f.nth(i), p) for i in range(37)]
    def Tj(a, b, j):
        return transvectant(a, b, j, p)
    def C(k):
        return Tj(coeff, coeff, 36-k)
    return [Tj(C(k), Tj(coeff, C(l), 18+l-k), 2*k-1)
            for k, l in kl]


def det(a,b,c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def small():
    f, xs, R = check_series(demo, (0,0), (6,18), 2)
    assert sum(xs) == Q(40739,100)
    d = 306060158153201849
    assert factorint(d) == {211:1, 709:1, 873979:1, 2340869:1}
    assert R == d*Q(3,10000)**2
    print("Explicit fiber", d, "at", [str(x) for x in xs])
    return f


def second_certificate():
    f = small()
    coeff = triples(f, 101, [(2,16), (4,14), (4,16)])
    assert coeff == [[34,71,70],[83,88,39],[76,30,92]]
    assert det(*coeff) % 101 == 75
    N, B = trace(demo, (0,0))
    V = [(N*N+j*B*B).set_domain("ZZ") for j in (1,2)]
    for v,p in zip(V, (19,29)):
        # Direct finite-field irreducibility test using x^(p^i)-x.
        v = v.set_modulus(p)
        x = Poly(X, X, modulus=p)
        z = x
        for i in range(1,19):
            z = (z**p) % v
            if i in (6,9):
                assert v.gcd(z-x).degree() == 0
        assert z == x
    assert size(demo, 5) == 9
    check(demo, (6,18))
    assert mul(demo, (6,18), 9) is not None
    d = 306060158153201849
    xs = [add(demo,(6,18),mul(demo,(0,0),j))[0] for j in range(9)]
    certificate = [(17,7,14,389),(41,33,35,107),(61,13,59,106),
                   (73,35,33,217),(89,2,75,173),(89,2,27,22),
                   (89,2,86,150),(97,57,46,154),(113,91,18,118)]
    rows = []
    for p,r,s,mask in certificate:
        assert d % p and f.discriminant() % p
        def label(t):
            assert f.eval(t) % p == 0
            return d if V[0].eval(t) % p == 0 else 1
        def bit(z):
            v = field(z, p)
            assert v
            return int(pow(v,(p-1)//2,p) == p-1)
        bits = [bit((x-r)*(xs[0]-s)/((x-s)*(xs[0]-r))) for x in xs[1:]]
        bits.append(bit(label(r)*label(s)))
        assert sum(b<<i for i,b in enumerate(bits)) == mask
        rows.append(mask)
    assert all(any((v&mask).bit_count()%2 for mask in rows)
               for v in range(1,512))
    print("Three covariants, two irreducibilities and nine independent local rows checked.")


if __name__ == "__main__":
    inputs()
    second_certificate()
