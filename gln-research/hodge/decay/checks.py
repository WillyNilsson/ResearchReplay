"""Exact local sign and normalization checks. Run with Python 3 and SymPy."""
from itertools import permutations
from math import factorial
from sympy import I, Matrix, Rational, eye, symbols, trace, zeros


def metric_jet():
    """Check the (2,2) identity at one point of a Hermitian metric."""
    z = symbols("z0 z1")
    b = symbols("b0 b1")  # formal conjugates
    origin = dict.fromkeys(z + b, 0)
    a = [Matrix([[1, 2 * I], [0, -1]]), Matrix([[0, -1], [1 + I, 0]])]
    h = Matrix([[1, I], [-I, -1]])
    u = Matrix([[2, 1 + I], [I, -2]])

    def bracket(v, w):
        return v * w - w * v

    # s(0)=0. Choose the coefficient of z1 b1 to impose HYM at 0.
    h2 = -h - sum((bracket(v, v.H) for v in a), zeros(2)) / 2
    s = h*z[0]*b[0] + h2*z[1]*b[1] + u*z[0]*b[1] + u.H*z[1]*b[0]
    for j in range(2):
        s += a[j]*z[j] + a[j].H*b[j]
    # At zero the mixed (j,k) coefficient of F=bar d (W^-1 d W)
    # is -s_jk - [s_j,s_bk]/2 in dz_j db_k order.
    F = [[-s.diff(x, y) - bracket(v, w.H)/2
          for y, w in zip(b, a)] for x, v in zip(z, a)]
    assert (F[0][0] + F[1][1]).expand() == zeros(2)
    lhs = 2*trace(F[0][0]*F[1][1] - F[0][1]*F[1][0])
    assert lhs.expand() != 0

    # Construct the integrated A_t directly from the two exponentials.
    # Since s(0)=0, degree 2 in A_t uses total power at most 3.
    powers = [eye(2), s, s*s, s*s*s]
    rhs = 0
    for j, l in permutations(range(2)):
        for k, m in permutations(range(2)):
            coefficient = 0
            for n in range(1, 4):
                for v in range(4-n):
                    c = Rational((-1)**v, factorial(v)*factorial(n)*(v+n+1))
                    # Differentiate the product with the two exterior derivatives.
                    factors = (powers[v], powers[n].diff(z[l]), s.diff(b[m]))
                    for i1 in range(3):
                        for i2 in range(3):
                            terms = []
                            for index, term in enumerate(factors):
                                if index == i1:
                                    term = term.diff(z[j])
                                if index == i2:
                                    term = term.diff(b[k])
                                terms.append(term.xreplace(origin))
                            coefficient += c*trace(terms[0]*terms[1]*terms[2])
            rhs += -2*(-1)**(j+k)*coefficient
    assert (lhs - rhs).expand() == 0
    print("Bott-Chern identity at a primitive, noncommuting jet:", lhs.expand())


def cutoff_signs():
    """Differentiate the products of complement cutoffs in the relative complex."""
    tests = 0
    for n in range(1, 13):
        for mask in range(1 << n):
            present = [v for v in range(n) if mask & (1 << v)]
            for a in range(n):
                if a in present:
                    continue
                sign = (-1)**sum(i < a for i in present)
                assert sign == (-1)**sorted([a] + present).index(a)
                for b in range(a+1, n):
                    if b in present:
                        continue
                    def rule(l, x):
                        return (-1)**sorted([x] + l).index(x)
                    assert sign*rule(present+[a], b) == -rule(present,b)*rule(present+[b],a)
                    tests += 1
    print("Pairs of cancelling restriction paths:", tests)


if __name__ == "__main__":
    metric_jet()
    cutoff_signs()
