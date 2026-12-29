"""Small exact checks for realize.tex. Requires Python 3 and SymPy."""
from math import comb, factorial
from sympy import Matrix, Rational, eye, zeros
from sympy.ntheory.modular import crt


def jordan(k, scalar):
    return Matrix(k, k, lambda i, j: scalar if i == j else int(j == i + 1))


def cycle(a, matrix):
    k = matrix.rows
    c = zeros(k*a)
    c[:k, (a-1)*k:] = matrix
    c[k:, :(a-1)*k] = eye((a-1)*k)
    return c


def test_induction():
    cases = 0
    for a in range(1, 5):
        for e in range(2, 6):
            for k in range(1, 5):
                s = jordan(k, 3)
                # Components indexed in the order (j*a + i).
                insert = Matrix.vstack(*[Matrix.diag(*([s**(-j)]*a)) for j in range(e)])
                retract = Rational(1, e)*Matrix.hstack(
                    *[Matrix.diag(*([s**j]*a)) for j in range(e)])
                short, long = cycle(a, s), cycle(a*e, s**e)
                assert retract*insert == eye(a*k)
                assert long*insert == insert*short
                assert retract*long == short*retract
                cases += 1
    print(f"{cases} cyclic induction splittings, including Jordan blocks.")


def test_primary():
    cases = 0
    for p in (2, 3, 5):
        for m in (3, 7):
            for a in (2, 4, 6):
                for k in range(1, 6):
                    f = cycle(a, jordan(k, p**(a*m//2)))
                    z = f**2 - p**m*eye(a*k)
                    # Both square roots have one block of length k.
                    for b in (k-1, k, k+1):
                        assert a*k-(z**b).rank() == 2*min(b, k)
                    cases += 1
    print(f"{cases} checks of the kernel growth at the squared eigenvalue.")


def test_tensor():
    cases = 0
    for k in range(2, 9):
        for t in range(1, 9):
            b = 2*t*(k-1)
            # Top-right entry of (J_k(1) tensor ... tensor J_k(1) - 1)^n.
            def corner(n):
                return sum((-1)**(n-j)*comb(n, j)*comb(j, k-1)**(2*t)
                           for j in range(n+1))
            assert corner(b) == factorial(b)//(factorial(k-1)**(2*t)) > 0
            assert corner(b+1) == 0
            cases += 1
    print(f"{cases} tensor growth identities.")


def test_chart():
    primes = (2, 3, 5, 11)
    moduli = [p**3 for p in primes]
    values = [1 if p == 2 else p*p*pow(4, -1, p**3) % (p**3) for p in primes]
    constant, modulus = map(int, crt(moduli, values))
    # s(x,y,t)=constant+(y^2+y-x^3-x)t is only a residue representative.
    # No claim of global smoothness is made for that representative.
    for p in primes:
        assert (constant - Rational(p*p, 4)).p % p**3 == 0
        points = [(x, y) for x in range(p) for y in range(p)
                  if (y*y+y-x**3-x) % p == 0]
        assert all((2*y+1) % p or (3*x*x+1) % p for x, y in points)
        assert sum((z*(z-1)-u*v) % p == 0
                   for z in range(p) for u in range(p) for v in range(p)) == p*(p+1)
        print(f"p={p}, elliptic curve has {len(points)+1} points including infinity.")
    print(f"One constant term is {constant} modulo {modulus}.")


def test_local_coordinates():
    from math import prod

    def valuation(n, p):
        assert n != 0
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v

    count = 0
    for p in (2, 3, 5, 7):
        for size in (1, 2, 3, 4, 7, 11, 20):
            # Include centers that coincide even modulo p^2.
            centers = [p*p*i for i in range(size)]
            weights = [valuation(prod(x-y for y in centers if x != y), p)
                       for x in centers]
            a = 2*max(weights)+1
            for x, w in zip(centers, weights):
                depth = a-w
                coeff = [1]
                for y in centers:
                    if y != x:
                        assert depth > valuation(x-y, p)
                    old = coeff
                    coeff = [0]*(len(old)+1)
                    for j, v in enumerate(old):
                        coeff[j] += (x-y)*v
                        coeff[j+1] += p**depth*v
                assert all(c % p**a == 0 for c in coeff)
                reduced = [(c // p**a) % p for c in coeff]
                assert reduced[0] == 0 and reduced[1] and not any(reduced[2:])
                count += 1
    print(f"{count} integral coordinate substitutions with invertible linear reduction.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled.")
    test_induction()
    test_primary()
    test_tensor()
    test_chart()
    test_local_coordinates()
