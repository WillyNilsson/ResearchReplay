"""Independent finite tests for Lattice points and the rank required by a restriction kernel.

Python 3.10+ and the standard library. The programs do not test any claim
of priority or certify a general proof.
"""
from functools import reduce
from itertools import product
from math import comb, gcd, lcm
from operator import xor


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def vp(a, p):
    check(a != 0, "valuation of zero")
    s = 0
    while not a % p:
        s += 1
        a //= p
    return s


def differences(p, n):
    # For degree n-1 the interpolation identity centred at -1 has
    # interior terms of larger valuation, except at j=1.
    a = vp(n, p)
    for j in range(2, n):
        val = vp(comb(n, j), p)+a-vp(gcd(n, j-1), p)
        check(val > a, p, n, j, val)
    f = [comb(t+n-1, n-1) for t in range(n+1)]
    check(all(f[t] % (n//gcd(t, n)) == 0 for t in range(n+1)), p, n)
    check(sum((-1)**(n-1-i)*comb(n-1, i)*f[i] for i in range(n)) == 1, n)
    check(sum((-1)**(n-i)*comb(n, i)*f[i] for i in range(n+1)) == 0, n)


def weak_compositions(t, r):
    if r == 1:
        yield (t,)
    else:
        for i in range(t+1):
            for rest in weak_compositions(t-i, r-1):
                yield (i,)+rest


def polytope(p, orders):
    # Direct lattice points on the product of two simplices. Act by a
    # single cyclic rotation and count orbits, including at the boundary.
    a, b = orders
    delta = count = lattice = 0
    for i, j in product(range(a), range(b)):
        unseen = set(product(weak_compositions(i, a), weak_compositions(j, b)))
        num = len(unseen)
        check(num == comb(i+a-1, a-1)*comb(j+b-1, b-1), orders, i, j)
        lattice += num
        need = lcm(a//gcd(i, a), b//gcd(j, b))
        while unseen:
            x, y = start = next(iter(unseen))
            k = 0
            while True:
                unseen.remove((x, y))
                x = x[1:]+x[:1]
                y = y[1:]+y[:1]
                k += 1
                if (x, y) == start:
                    break
            check(k % need == 0, orders, i, j, k)
            count += 1
        delta += (-1)**(a+b-2-i-j)*comb(a-1, i)*comb(b-1, j)*num
    check(delta == 1, delta)
    print("orbit polytopes", p, orders, "lattice points", lattice,
          "orbits", count, "top difference", delta)


def rank(matrix):
    # All minors have absolute value <= 8**4 by Hadamard, so reduction
    # modulo the prime below preserves rank for these ternary matrices.
    prime = 65537
    pivots = {}
    for row in matrix:
        v = list(row)
        for j in range(len(row)):
            x = v[j] % prime
            if not x:
                continue
            if j not in pivots:
                inv = pow(x, -1, prime)
                pivots[j] = [(z*inv) % prime for z in v]
                break
            v = [(z-x*b) % prime for z, b in zip(v, pivots[j])]
    return len(pivots)


def groups():
    # r^i s^j, r^4=1, s r s^{-1}=r^{-1}, s^2=1 or r^2
    for name, shift in [('D8', 0), ('Q8', 2)]:
        def mul(a, b):
            i, j = a % 4, a//4
            k, t = b % 4, b//4
            return (i+(-1)**j*k+shift*j*t) % 4 + 4*(j ^ t)
        table = [[mul(i, j) for j in range(8)] for i in range(8)]
        check(all(mul(mul(i, j), k) == mul(i, mul(j, k))
                  for i, j, k in product(range(8), repeat=3)), name)
        yield name, table


def convolution(name, g):
    masks = {s: [x for x in range(8) if s >> x & 1] for s in range(256)}
    units = [m for m in masks if m.bit_count() & 1]

    def multiply(x, y):
        return reduce(xor, (1 << g[i][j] for i in masks[x] for j in masks[y]), 0)

    available = {1: set(), 2: set(), 4: set(), 8: set()}
    subgroups = 0
    for m, h in masks.items():
        if 0 in h and all(g[i][j] in h for i in h for j in h):
            subgroups += 1
            right = {multiply(m, v) for v in units}
            available[len(h)].update(multiply(u, z) for z in right for u in units)
    moves = [[row.index(j) for j in range(8)] for row in g]
    total = equal = 0
    for w in product(range(-1, 2), repeat=8):
        if not sum(w):
            continue
        total += 1
        size = gcd(sum(w), 8)
        d = rank([[w[k] for k in row] for row in moves])
        check(d*size >= 8, name, w, size, d)
        if d*size == 8:
            equal += 1
            mask = sum((x & 1) << j for j, x in enumerate(w))
            check(mask in available[size], "mod 2 double unit orbit", w)
    print(name, "subgroups", subgroups, "functions", total,
          "equalities checked modulo 2", equal)


if __name__ == "__main__":
    ntest = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        n = p
        while n <= 1024:
            differences(p, n)
            n *= p
            ntest += 1
    print("difference and simplex tests", ntest)
    for p, pair in [(2, (2, 4)), (2, (4, 4)), (2, (8, 2)), (3, (3, 3)), (5, (5, 5))]:
        polytope(p, pair)
    for example in groups():
        convolution(*example)
