"""Exact finite checks for discriminants.tex, using only the standard library.

These check algebraic identities and counterexamples. They prove neither the
analytic estimates nor the existence or properties of the number fields.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, prod
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def parts(n):
    answer = []
    p = 2
    while n > 1:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            answer.append(power)
        p += 1
    return answer


def weights():
    count = 0
    for degree in range(2, 301):
        for d in divisors(degree)[1:]:
            for order in permutations(parts(d)):
                charges = []
                index = degree
                for factor in order:
                    charges.append(index - index//factor)
                    index //= factor
                require(sum(charges) == degree - degree//d)
                for e in divisors(degree):
                    require(sum(c for c, a in zip(charges, order) if e % a == 0)
                            <= degree - degree//e)
                    count += 1
    print("Cyclic tame discriminant inequalities:", count)


def rank(rows, p):
    a = [[x % p for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [x*inv % p for x in a[r]]
        for k in range(r+1, len(a)):
            u = a[k][j]
            a[k] = [(x-u*y) % p for x, y in zip(a[k], a[r])]
        r += 1
    return r


def shifted(A, s):
    B = [row[:] for row in A]
    for i, x in enumerate(s):
        B[2*i][2*i+1] += x
        B[2*i+1][2*i] -= x
    return B


def slopes():
    count = 0
    for p in (2, 3):
        for entries in product(range(p), repeat=6):
            a = [[0]*4 for _ in range(4)]
            for (i,j), x in zip(combinations(range(4), 2), entries):
                a[i][j], a[j][i] = x, -x
            require(any(rank(shifted(a, s), p) == 4 for s in product((0,1), repeat=2)))
            count += 1
    # In dimension four at a single prime the scalar-shift assertion fails.
    # This is an obstruction for the matrix argument in higher dimension.
    a = shifted([[0]*4 for _ in range(4)], (0,1))
    require(all(rank(shifted(a, (s,s)), 2) == 2 for s in (0,1)))
    print("Two elliptic blocks with a winning shift:", count)
    print("One four-dimensional binary block with no winning shift: confirmed")


def orbits():
    rng = Random(31816)
    count = 0
    for n in (1, 2, 4, 8):
        # Semidirect product of C_n by inversion with a second C_2.
        group = list(product(range(n), range(2)))
        def invmul(g,h):
            return (((-1)**g[1]*(h[0]-g[0])) % n, g[1] ^ h[1])
        m = len(group)
        for _ in range(80):
            a = {(i,j,g): rng.randrange(2)
                 for i,j,g in product(range(2), range(2), group)}
            B = [[a[i,j,invmul(g,h)] for j,h in product(range(2),group)]
                 for i,g in product(range(2),group)]
            aug = [[sum(B[i*m][j*m:(j+1)*m]) % 2 for j in range(2)]
                   for i in range(2)]
            require((rank(aug,2) == 2) == (rank(B,2) == 2*m))
            # Summing rows as well loses the test.
            require(all(sum(row[j*m+k] for row in B[i*m:(i+1)*m]
                            for k in range(m)) % 2 == 0
                        for i,j in product(range(2), repeat=2)))
            count += 1
    # Failure outside p-groups: the 3-by-3 all-ones matrix.
    require(rank([[1,1,1]]*3,2) == 1 and 3 % 2 == 1)
    print("Regular orbit invertibility tests in characteristic two:", count)
    print("Double sums and the C3 exception: confirmed")


def symbols():
    # Order six, two active roots and one deleted point at each prime.
    # Run the local Fourier expansion in Q[z]/(z^2-z+1) exactly.
    roots = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    def exponent_table(q):
        gen = next(x for x in range(2,q) if len({pow(x,i,q) for i in range(q-1)}) == q-1)
        return {pow(gen,i,q): i % 6 for i in range(q-1)}
    primes = [13,19,31]
    tables = [exponent_table(q) for q in primes]
    def local(q,table,x,target):
        if (x % q) in (0,1,2):
            return 0
        e = (table[x % q] - table[(x-1) % q] - target) % 6
        expansion = [roots[(j*e) % 6] for j in range(6)]
        a,b = map(sum,zip(*expansion))
        require((a,b) == (6*int(e == 0),0))
        return a//6
    target = (2,3,5)
    densities = [[local(q,tbl,x,y) for x in range(q)]
                 for q,tbl,y in zip(primes,tables,target)]
    M = prod(primes)
    tests = 0
    for step in (1,2,7,10):
        require(gcd(step,M) == 1)
        for base in (1,4,9):
            count = sum(all(a[(base+step*x) % q] for q,a in zip(primes,densities))
                        for x in range(M))
            require(count == prod(map(sum,densities)) > 0)
            tests += 1
    print("Order-six Fourier indicators and complete progression counts:", tests)


def sieve():
    def trunc(k, degree):
        return sum((-1)**j*comb(k,j) for j in range(min(k,degree)+1))
    tests = 0
    for R in range(3):
        for hits in product(range(11), repeat=4):
            upper = [trunc(k,2*(R+i)) for i,k in enumerate(hits)]
            lower = [trunc(k,2*(R+i)+1) for i,k in enumerate(hits)]
            value = prod(upper) - sum((u-l)*prod(upper[:i]+upper[i+1:])
                                      for i,(u,l) in enumerate(zip(upper,lower)))
            require(value <= int(not any(hits)))
            tests += 1
        require(sum(Fraction(2*(R+i)+1,2**i) for i in range(40)) < 4*R+6)
    print("Pointwise lower sieve inequalities:", tests)


if __name__ == "__main__":
    weights()
    slopes()
    orbits()
    symbols()
    sieve()
