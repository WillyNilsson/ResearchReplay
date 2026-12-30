"""Finite sign and count checks for half.tex. Standard Python 3, run without -O.
Exact rational calculations and small Gaussian integers. Limits are diagnostics.
No conclusions about the actual algebraicity of Hodge classes follow from this.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, permutations
from math import comb, exp, pi, sqrt
from random import Random


# Elliptic curve basis 1, a, b, point. Pair a with b positively.
degree = (0, 1, 1, 2)
dual = (3, 2, 1, 0)
sgn = (1, 1, -1, 1)


def P(X, Y):
    assert len(X) == len(Y)
    q, total = 0, 1
    for i, j in zip(X, Y):
        if j != dual[i]:
            return 0
        total *= sgn[i]*(-1)**(q*degree[i])
        q += degree[j]
    return total


def star(X):
    sign = (-1)**sum(degree[i]*degree[j] for a, i in enumerate(X) for j in X[a+1:])
    for i in X:
        sign *= sgn[i]
    return tuple(dual[i] for i in X), sign


def sign_cases():
    rng = Random(54129)
    seen = 0
    for m in range(1, 6):
        words = list(product(range(4), repeat=m))
        for X in words:
            Y, s = star(X)
            Z, t = star(Y)
            assert X == Z and s*t == (-1)**sum(degree[i] for i in X)
            assert s*P(X,Y) == 1
        for r in range(0, 2*m+1, 2):
            basis = [X for X in words if sum(degree[i] for i in X) == r]
            for _ in range(8):
                y = {X:complex(rng.randint(-3,3),rng.randint(-3,3))
                     for X in rng.sample(basis, min(14,len(basis)))}
                # Small Gaussian integers, exact as binary real and imaginary parts.
                ystar = {star(X)[0]:star(X)[1]*a.conjugate() for X,a in y.items()}
                K, gram = Counter(), Counter()
                for X, a in y.items():
                    i, A = X[0], X[1:]
                    for Y, b in ystar.items():
                        j, B = Y[0], Y[1:]
                        cross = (-1)**(degree[j]*sum(degree[k] for k in A))
                        K[i,j] += a*b*cross*P(A,B)
                    for Y, b in y.items():
                        if A == Y[1:]:
                            gram[i,Y[0]] += a*b.conjugate()
                for i, j in product(range(4), repeat=2):
                    acted = sum(K[i,k]*P((k,), (j,)) for k in range(4))
                    assert acted == gram[i,j]*(-1)**degree[j]
                seen += 1
    return seen


def finite_orbits():
    # Orbit interpolation for S_3 in its permutation representation.
    seen = 0
    for v in product(range(-2,3),repeat=3):
        O = set(permutations(v))
        dots = {w:sum(a*b for a,b in zip(w,v)) for w in O}
        levels = set(dots.values())-{dots[v]}
        coeffs = [Fraction(1)]
        for t in levels:
            c = [Fraction(0)]*(len(coeffs)+1)
            for i, a in enumerate(coeffs):
                c[i] -= t*a/(dots[v]-t)
                c[i+1] += a/(dots[v]-t)
            coeffs = c
        out = tuple(sum(a*sum(w[j]*dots[w]**i for w in O)
                        for i, a in enumerate(coeffs)) for j in range(3))
        assert out == v
        seen += 1
    return seen


def powercoeff(a, m, j):
    # Logarithmic derivative recursion from F (F^m)' = m F' F^m.
    assert a[0] == 1
    b = [1]
    for k in range(1,j+1):
        v = sum(((m+1)*i-k)*a[i]*b[k-i] for i in range(1,min(k,len(a)-1)+1))
        assert v % k == 0
        b.append(v//k)
    return b[j]


def exact_middle(m):
    # For weight zero choose equal numbers of both primitive letters.
    F = [1,2,3,3,2,1]
    T = [1,2,2,2,2,1]
    many = powercoeff(F,2*m,5*m)
    zero = sum(comb(2*m,2*j)*comb(2*j,j)*powercoeff(T,2*m-2*j,5*(m-j))
               for j in range(m+1))
    assert 0 < zero <= many and (many+zero)%2 == 0
    return many, zero


def verify_middle():
    letters = [(i+a,0) for i in range(5) for a in range(2)]+[(2,-1),(3,1)]
    assert sum((2*i-5)**2 for i,w in letters) == 4*23
    assert sum((2*i-5)*w for i,w in letters) == 2
    assert sum(w*w for i,w in letters) == 2
    V = Counter({(0,0):1})
    for j in range(1,25):
        W = Counter()
        for (r,w),a in V.items():
            for i,s in letters:
                W[r+i,w+s] += a
        V = W
        if j%2 == 0:
            m = j//2
            many, zero = exact_middle(m)
            assert zero == V[5*m,0]
            assert many == sum(a for (r,w),a in V.items() if r==5*m)
            assert (many+zero)//2 == sum(a for (r,w),a in V.items() if r==5*m and w>=0)
    print("Middle count agreement through 24 tensor factors")
    for m in (4,16,64,128):
        many, zero = exact_middle(m)
        print("  m =",m, "sqrt(m) times the central zero-weight fraction:", round(sqrt(m)*(zero/many),7))
    print("  predicted limit:",round(sqrt(23/(15*pi)),7))


def verify_sparse():
    for p in (2,3):
        F = [1]*(2*p+1)
        F[p] = 2
        R = F[:]
        R[p] = 0
        for m in (16,64,256,1024):
            j = round(m**(1-1/p))
            a, b = powercoeff(F,m,j), powercoeff(R,m,j)
            # In the eigenbasis exactly one of the two middle letters is negative.
            plus = [1]*(2*p+1)
            c = sum(comb(m,k)*powercoeff(plus,m-k,j-p*k) for k in range(0,j//p+1,2))
            assert 2*c == a+b
            print("  p,m,j =",p,m,j,"retained:",round(c/a,7))
    print("  predicted limit at lambda=1:",round((1+exp(-2))/2,7))


if __name__ == '__main__':
    print("Graded Gram contractions:", sign_cases())
    print("Finite orbit interpolations:", finite_orbits())
    verify_middle()
    verify_sparse()

