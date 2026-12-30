"""Exact finite checks for descent.tex. Run with Python 3 and SymPy 1.14.

These check examples of the linear algebra. They cannot verify the
decomposition theorem, the cohomology comparisons, or any conjecture.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial

import sympy as sp


def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def solve_last(matrix, rhs):
    """Fraction-free elimination, with nonzero leading minors in our cases."""
    size = len(matrix)
    a = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    previous = 1
    for j in range(size):
        pivot = a[j][j]
        assert pivot > 0
        for i in range(j+1, size):
            for k in range(j+1, size+1):
                value = pivot * a[i][k] - a[i][j] * a[j][k]
                a[i][k], remainder = divmod(value, previous)
                assert not remainder
        previous = pivot
    answer = [Q(0)] * size
    for i in range(size-1, -1, -1):
        left = a[i][-1] - sum(a[i][j] * answer[j] for j in range(i+1, size))
        answer[i] = Q(left, a[i][i])
    assert [sum(v*c for v, c in zip(row, answer)) for row in matrix] == rhs
    return previous, answer


def check_pascal():
    count = 0
    for a in range(16):
        for d in range(1, 21):
            for r in range(min(11, d)):
                matrix = [[binom(a+d, d-r+p-q) for q in range(r+1)]
                          for p in range(r+1)]
                det, coeffs = solve_last(matrix, [0]*r + [1])
                minor, _ = solve_last([row[1:] for row in matrix[:-1]], [0]*r)
                assert det * coeffs[0] == (-1)**r * minor
                assert minor > 0
                count += 1
            # At the boundary d=r the proposed coefficient can be zero.
            r = d
            matrix = [[binom(a+d, p-q) for q in range(r+1)] for p in range(r+1)]
            assert solve_last(matrix, [0]*r + [1])[1][0] == 0
    print(count, "Pascal systems and", 16*20, "boundary cases")


def check_strings():
    count = 0
    for m in range(1, 65):
        b = 2*m+3
        for n in range(2, m+2):
            c = [Q(b**i + (-1)**i*(-1 + Q(i, n)*(1-(-b)**n)),
                   (1+b)**2*b**i) for i in range(n+1)]
            assert c[0] == c[n] == 0 and all(c[1:n])
            for i in range(1, n):
                assert c[i-1] + 2*b*c[i] + b*b*c[i+1] == 1
                count += 1
    print(count, "one-step string equations")
    count = 0
    # In each of these examples we use one common b and a_q for all strings.
    b = 47
    for n in range(2, 22):
        for k in range(1, n):
            matrix = [[binom(2*k, k+s-j) for s in range(n-k)]
                      for j in range(n-k)]
            u = solve_last(matrix, [b**j for j in range(n-k)])[1]
            c = [Q(0)]*k + [v/b**(k+s) for s, v in enumerate(u)] + [Q(0)]*k
            assert all(c[k:n])
            for j in range(n-k):
                assert sum(comb(2*k,h)*b**h*c[j+h] for h in range(2*k+1)) == 1
            for j in range(1, n):
                assert sum(2**q*c[j+k-1-q] for q in range(k)) != 0
            count += 1
    print(count, "partial inverse systems")


def scroll(d, n):
    """Blow up P_{P^d}(O^n + O(1)) along its quotient O(1) section.

    z is the base hyperplane, x the original relative hyperplane and y
    the exceptional divisor. Relations are z^(d+1) = x^n (x-z) =
    (x-z)y = (x-y)^n = 0. Use the projective bundle and blowup bases.
    """
    basis = [(a, i, 0) for a in range(d+1) for i in range(n+1)]
    basis += [(a, 0, j) for a in range(d+1) for j in range(1, n)]
    basis.sort(key=sum)
    length = len(basis)

    def monomial(a, i, j):
        if j:
            a, i = a+i, 0
        if i > n:
            a, i = a+i-n, n
        if a > d:
            return sp.zeros(length, 1)
        if j == n:
            return sum(((-1)**(n+1+h)*comb(n,h)*monomial(a,n-h,h)
                        for h in range(n)), sp.zeros(length, 1))
        v = sp.zeros(length, 1)
        v[basis.index((a, i, j))] = 1
        return v

    z, x, y = [sp.Matrix.hstack(*(monomial(a+s,i+t,j+u) for a,i,j in basis))
               for s,t,u in [(1,0,0), (0,1,0), (0,0,1)]]
    assert z*x == x*z and z*y == y*z and x*y == y*x
    assert (x-y)**n == sp.zeros(length)
    return basis, z, x, y


def lowering(basis, m, raising):
    """Construct the lowering by induction using complementary inverses."""
    pos = [[i for i, v in enumerate(basis) if sum(v)==j] for j in range(m+1)]

    @lru_cache(None)
    def power(i, j):
        if j == i:
            return sp.eye(len(pos[i]))
        return (raising.extract(pos[j],pos[j-1])*power(i,j-1)).applyfunc(sp.expand)

    result = sp.zeros(len(basis))
    blocks = {}
    for j in range(1, m+1):
        if 2*j <= m:
            a = m-2*j+2
            # Write u = raising*v + primitive.
            preimage = power(j-1, j-1+a).inv(method='DM')*power(j,j-1+a)
            op = a*sp.eye(len(pos[j-1]))
            if j > 1:
                op += power(j-2,j-1)*blocks[j-1]
        else:
            i = m-j
            # Write u = raising^(j-i)*v.
            preimage = power(i, j).inv(method='DM')
            op = (j-i)*power(i,j-1)
            if i:
                op += power(i-1,j-1)*blocks[i]
        blocks[j] = (op*preimage).applyfunc(sp.cancel)
        for ii, a in enumerate(pos[j-1]):
            for jj, b in enumerate(pos[j]):
                result[a,b] = blocks[j][ii,jj]
    grading = sp.diag(*(2*sum(v)-m for v in basis))
    assert (raising*result-result*raising).applyfunc(sp.cancel) == grading
    return result


def at_zero(v, t):
    """Evaluate the regular part at zero after an explicit pole cancellation."""
    a, b = sp.cancel(v).as_numer_denom()
    assert b.subs(t, 0) != 0
    return a.subs(t, 0)/b.subs(t, 0)


def constant(v, t):
    if not v:
        return sp.S.Zero
    # Formal division up to the constant term, allowing higher poles.
    a,b = (sp.Poly(w, t) for w in v.as_numer_denom())
    k = min(i for (i,), c in b.terms() if c)
    out = []
    for j in range(k+1):
        out.append((a.nth(j)-sum(out[j-i]*b.nth(k+i)
                                 for i in range(1, j+1)))/b.nth(k))
    return out[-1]


def check_two_limits():
    t, u = sp.symbols("t u")
    first = second = 0
    for n in (2, 3, 4):
        fb, _, h, exc = scroll(0, n)
        fiber = lowering(fb, n, h+u*(2*h-exc))
        j = [fb.index((0, i, 0)) for i in range(n+1)]
        returned = fiber.extract(j, j).applyfunc(lambda v: at_zero(v,u))
        target = sp.zeros(n+1)
        for i in range(1, n+1):
            target[i-1,i] = i*(n+1-i)
        assert returned == target
        second += 1
        for d in range(1, 6-n):
            basis, z, x, y = scroll(d, n)
            rho = sp.eye(len(basis)).extract([basis.index(v) for v in fb],
                                             list(range(len(basis))))
            for parameter in (1, 3):
                g = x+3*z
                c = 2*x+4*z-y
                lam = lowering(basis, n+d, z+t*(g+parameter*c))
                edge = (rho*lam).applyfunc(lambda v: at_zero(t*v,t))
                assert (edge-fiber.subs(u,parameter)*rho).applyfunc(sp.cancel).is_zero_matrix
                r0 = lam.applyfunc(lambda v: constant(v,t))**d
                assert z**d*r0*z**d == factorial(d)**2*z**d
                # Check that the section fixes the whole geometric fiber here.
                projector = r0*z**d/factorial(d)**2
                assert rho*projector == rho and projector**2 == projector
                first += 1
    print(first, "scroll calculations and", second, "exceptional-fiber limits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_pascal()
    check_strings()
    check_two_limits()
