"""Exact finite tests for The primitive part of one diagonal. No external packages."""
from fractions import Fraction as F
from math import comb


def inverse(n, b):
    # Solve the Dirichlet tridiagonal problem, independently of the closed form.
    diag = [F(2)] * n
    rhs = [F(0)] + [b**i for i in range(n-1)]
    for i in range(2, n):
        diag[i] -= 1 / diag[i-1]
        rhs[i] -= rhs[i-1] / diag[i-1]
    d = [F()] * (n+1)
    for i in reversed(range(1, n)):
        d[i] = (rhs[i] - d[i+1]) / diag[i]
    return [v / b**i for i, v in enumerate(d)]


def eigen(n, i, b):
    return (1-(-b)**n) / (n*(1+b)*(-b)**i)


def solve(a, rhs):
    a = [list(map(F, row)) + [F(y)] for row, y in zip(a, rhs)]
    for j in range(len(rhs)):
        r = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[r] = a[r], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for k in range(len(a)):
            if k != j:
                a[k] = [u - a[k][j]*v for u, v in zip(a[k], a[j])]
    return [row[-1] for row in a]


def decompose(n, q, i):
    # Tensor a string of length n with a string of length q+1.
    # Derive the lowest-weight vector at level h using F_1 + F_2.
    cols = []
    for h in range(min(q, i, n-1)+1):
        v = [F(1)]
        for t in range(h):
            v.append(-v[-1]*(h-t)*(n-h+t)/((t+1)*(q-t)))
        # Raise this vector i-h times with E_1 + E_2.
        cols.append([sum(x*comb(i-h, u-t) for t, x in enumerate(v) if u >= t)
                     for u in range(min(i, q)+1)])
    weights = solve(zip(*cols), [1] + [0]*(len(cols)-1))
    return [(weights[h], col[1], n+q-2*h, i-h) for h, col in enumerate(cols)]


def test():
    slopes = sorted({F(a, c) for a in range(1, 13) for c in range(1, 13)})
    count = links = mixed = 0
    exceptional = set()
    for b in slopes:
        seen = {}
        for n in range(1, 25):
            c = inverse(n, b)
            assert c[0] == c[n] == 0
            for i, v in enumerate(c):
                assert b**i*v == (b**i+(-1)**i*(-1+F(i,n)*(1-(-b)**n)))/(1+b)**2
                if i == n:
                    break
                x = 1 - (1+b)*(c[i]+b*c[i+1])
                assert x == eigen(n, i, b) == eigen(n, n-i-1, 1/b)
                if i:
                    assert eigen(n, i-1, b) + b*x == 0
                    zero = ((b, n, i) in [(F(1,2), 3, 2), (2, 3, 1)] or
                            (b == 1 and n % 2 == i % 2 == 0))
                    assert (v == 0) == zero
                    links += 1
                if x in seen:
                    exceptional.add(b)
                seen[x] = n, i
                count += 1
    assert exceptional == {F(1,2), F(1), F(2)}
    for n in range(2, 49):
        for i in range(1, n):
            h = decompose(n, 1, i)
            for b in map(F, [F(2,3), F(1,2), 1, 2, 3, F(10,9)]):
                v = sum(w*t*eigen(l, j, b) for w,t,l,j in h)
                assert v == F(i*(n-i), n)*(eigen(n+1, i, b)-eigen(n-1, i-1, b))
                assert bool(v) == (b != 1 or n % 2 == 0)
                mixed += 1
            g = decompose(n, 2, i)
            v = sum(w*t*eigen(l, j, F(1)) for w,t,l,j in g)
            if n % 2:
                assert v == (-1)**i * F(2*i*(n-i)*(n-2*i), n*(n*n-4))
                assert v != 0
            else:
                assert v == 0
            mixed += 1
    print(len(slopes), "positive reduced ratios (numerator and denominator <= 12)")
    print(count, "spectral positions and", links, "internal links through length 24")
    print("ratios with collisions:", ", ".join(map(str, sorted(exceptional))))
    print(mixed, "tensor blocks by independent lowest-weight reconstruction through length 48")
    print("All exact checks passed. Algebraicity is not tested.")


if __name__ == "__main__":
    test()
