#!/usr/bin/env python3
"""Small exact checks for summands.tex. No arithmetic geometry assumptions checked."""
from itertools import product, combinations
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O")


def module(n):
    k = n*(n-1)//2

    def red(x, y):
        c, r = divmod(x, n)
        return r, (y - k*c) % n

    def sigma(v, j=1):
        a, b = v
        return red(a, b + j*a)

    def mul(i, v):
        return red(i*v[0], i*v[1])

    # The matrix of a perfect invariant pairing, values modulo n^2.
    # <z,w'>=1/n, <w,z'>=-1/n, n<w,w'>=-k/n modulo 1.
    def pairing(v, u):
        a, b = v
        c, d = u
        return (-k*a*c + n*(b*c - a*d)) % (n*n)

    zero = (0, 0)
    w, z = (1, 0), (0, 1)
    sizes = {d: 0 for d in range(1, 2*n+1) if 2*n % d == 0}
    fixed = 0
    for v in product(range(n), repeat=2):
        a, b = v
        assert sigma(v, n) == v
        assert red(n*a, n*b + k*a) == zero
        if sigma(v) == v:
            assert a == 0
            fixed += 1
        for u in (w, z):
            assert pairing(sigma(v), sigma(u)) == pairing(v, u)
            assert pairing((a+n, b+k), u) == pairing(v, u)
            assert pairing(u, (a+n, b+k)) == pairing(u, v)
        assert v == zero or pairing(v, w) or pairing(v, z)
        for d in sizes:
            sizes[d] += int(mul(d, v) == zero)
    assert fixed == n
    e = gcd(2, n)
    assert all(t == gcd(d, n*e)*gcd(d, n//e) for d, t in sizes.items())


def fibres(n):
    from math import comb

    def red(q, a, b):
        j, r = divmod(a, q)
        return r, (b - j*comb(q, 2)) % q

    def up(v, d, n):
        a, b = v
        c = n//d
        return red(n, c*a, c*b + d*comb(c, 2)*a)

    total = 0
    for d in range(2, n):
        if n % d:
            continue
        seen = set()
        for v in product(range(d), repeat=2):
            u = up(v, d, n)
            assert red(d, *u) == red(d, (n//d)*v[0], (n//d)*v[1])
            seen.add(u)
            for e in range(d, n+1, d):
                if n % e == 0:
                    assert up(up(v, d, e), e, n) == u
        assert len(seen) == d*d
        for a, b in product(range(n), repeat=2):
            left = up(red(d, a, b), d, n)
            c = n//d
            assert left == red(n, c*a, sum(b + i*d*a for i in range(c)))
            total += 1
    return total


def rank(matrix, p):
    b = [list(r) for r in matrix]
    n = len(b)
    r = 0
    for j in range(len(b[0])):
        pivot = next((i for i in range(r, n) if b[i][j] % p), None)
        if pivot is None:
            continue
        b[pivot], b[r] = b[r], b[pivot]
        inv = pow(b[r][j], -1, p)
        for i in range(r+1, n):
            c = b[i][j]*inv % p
            b[i] = [(x-c*y) % p for x, y in zip(b[i], b[r])]
        r += 1
    return r


def alternation(p, s, h):
    # Test the dimension formula on every possible s by h matrix U.
    pairs = list(combinations(range(s), 2))
    total = 0
    for u in product(range(p), repeat=s*h):
        a = rank([u[h*i:h*i+h] for i in range(s)], p)
        basis = []
        for i, j in pairs:
            out = [0]*(s*h)
            out[i*h:i*h+h] = u[j*h:j*h+h]
            out[j*h:j*h+h] = [-v for v in u[i*h:i*h+h]]
            basis.append(out)
        assert rank(basis, p) == s*a-a*(a+1)//2
        total += 1
    return total


def commutator(n):
    # Central extension with differential df = a cup b, including even n.
    def prod(x, y):
        a, b, t = x
        c, d, u = y
        return (a+c) % n, (b+d) % n, (t+u-a*d) % n

    def inv(x):
        a, b, t = x
        return -a, -b, -t-a*b

    for a, b, c, d in product(range(n), repeat=4):
        x, y = (a, b, 7), (c, d, 4)
        gamma = prod(prod(x, y), prod(inv(x), inv(y)))
        assert gamma == (0, 0, (c*b-a*d) % n)
    return n**4


def increments(n, r, h, odd=False):
    # Compare local equations to the three moment tests over Z/n.
    # Nonscalar D is allowed, including an involution at composite n.
    u = r + 2 + r % 2
    a = [1, 1] + [0]*(u-2)
    b = [1, 0, -1] + [0]*(u-3)
    eps = [1, -1]*(u//2)
    delta = r % 2
    if odd:
        assert n % 2 and r % 2
        u, delta = r+2, 0
        a = [1, -1] + [0]*(u-2)
        eps = [1, 1, -2] + [1, -1]*((r-1)//2)
    L = [[a[i]+a[j]+delta*b[i]*b[j] for j in range(u)]
         for i in range(u)]
    assert all(sum(x*y for x, y in zip(row, eps)) == 0 for row in L)
    # Use one scalar endomorphism or a nondiagonal one in dimension 2.
    count = free = 0
    for tup in product(range(n), repeat=h*u):
        P = [tup[j::h] for j in range(h)]
        S = [sum(v) % n for v in P]
        DS = [3*S[0]] if h == 1 else [S[1], S[0]]
        ok = (not any(S) and all((v[0]+a[1]*v[1]) % n == 0 and
                                 delta*(v[0]-v[2]) % n == 0 for v in P))
        # Recover local readings by summing only the off-diagonal entries.
        for j, row in enumerate(L):
            vj = sum(e*l for i, (e, l) in enumerate(zip(eps, row)) if i != j)
            if any((sum(x*y for i, (x, y) in enumerate(zip(v, row)) if i != j)
                    + DS[q] - pow(eps[j], -1, n)*vj*v[j]) % n for q, v in enumerate(P)):
                admissible = False
                break
        else:
            admissible = True
        assert admissible == ok
        if ok:
            count += 1
            if not any(v[-1] for v in P):
                free += 1
    assert count == n**(h*r)
    assert free == n**(h*(r-1))
    return n**(h*u)


def mixed(old, m):
    """Check all subgroups of G x C_m, including graphs and nested graphs."""
    from math import comb

    def times(a, b):
        return tuple(a[i] for i in b)

    one = tuple(range(len(old[0])))
    pairs = list(product(old, range(m)))
    identity = (one, 0)
    mult = {(a, b): (times(a[0], b[0]), (a[1]+b[1]) % m)
            for a in pairs for b in pairs}

    def extend(H, x):
        out = set(H)
        todo = [x]
        while todo:
            t = todo.pop()
            if t not in out:
                out.add(t)
                todo.extend(mult[t, v] for v in H)
                todo.append(mult[t, x])
        return frozenset(out)

    first = frozenset([identity])
    groups = {first}
    todo = [first]
    while todo:
        H = todo.pop()
        for x in pairs:
            if x not in H:
                J = extend(H, x)
                if J not in groups:
                    groups.add(J)
                    todo.append(J)

    def coordinates(H):
        n = m//sum(a == one for a, _ in H)
        graph = {a: b % n for a, b in H}
        assert all(graph[a] == b % n for a, b in H)
        chart = {}
        reps = []
        for g in old:
            if g in chart:
                continue
            reps.append(g)
            for a, b in graph.items():
                chart[times(a, g)] = (g, b)
        assert len(reps)*len(graph) == len(old)
        return n, reps, chart

    data = {H: coordinates(H) for H in groups}

    def reduce(n, x):
        a, b = x
        c, r = divmod(a, n)
        return r, (b - c*comb(n, 2)) % n

    def add(n, v, w):
        return reduce(n, (v[0]+w[0], v[1]+w[1]))

    def shift(n, j, v):
        return reduce(n, (v[0], v[1]+j*v[0]))

    def repeat(d, n, v):
        c = n//d
        return reduce(n, (c*v[0], c*v[1]+d*comb(c, 2)*v[0]))

    def res(J, H, x):
        d, _, chart = data[J]
        n, reps, _ = data[H]
        result = {}
        for g in reps:
            r, j = chart[g]
            result[g] = repeat(d, n, shift(d, j, x[r]))
        return result

    zero = (0, 0)

    def cor(H, J, x):
        d, reps, chart = data[J]
        result = dict.fromkeys(reps, zero)
        for g, v in x.items():
            r, j = chart[g]
            result[r] = add(d, result[r], shift(d, -j, v))
        return result

    def generators(H):
        n, reps, _ = data[H]
        if n == 1:
            return
        for g, v in product(reps, ((1, 0), (0, 1))):
            yield {h: (v if h == g else zero) for h in reps}

    edges = 0
    for J in groups:
        d, _, _ = data[J]
        for x in generators(first):
            trace = dict.fromkeys(old, zero)
            for (g, j), h in product(J, old):
                i = times(g, h)
                trace[i] = add(m, trace[i], shift(m, j, x[h]))
            assert res(J, first, cor(first, J, x)) == trace
        for H in groups:
            if not H < J:
                continue
            edges += 1
            q = len(J)//len(H)
            for x in generators(J):
                y = res(J, H, x)
                assert res(H, first, y) == res(J, first, x)
                assert cor(H, J, y) == {g: reduce(d, (q*a, q*b))
                                         for g, (a, b) in x.items()}
            for x in generators(first):
                assert cor(H, J, cor(first, H, x)) == cor(first, J, x)
    return len(groups), edges


if __name__ == "__main__":
    for n in range(2, 49):
        module(n)
    print("Cyclic degrees 2 to 48: invariant factors, norm, fixed subgroup and perfect pairing pass.")
    print("Transfer, inclusion, transitivity and orbit-sum checks on",
          sum(fibres(n) for n in range(2, 49)), "module elements with a chosen subfield.")
    count = sum(alternation(*args) for args in [(2, 4, 3), (3, 3, 2), (5, 2, 2)])
    print("Alternating matrix image dimension verified for all", count, "input matrices.")
    print("Commutator sign and central coordinate verified on",
          sum(commutator(n) for n in (2, 3, 4, 6, 8, 9, 12, 16)), "tuples.")
    inputs = [(n, r, 1) for n in range(2, 7) for r in (1, 2, 3, 4)]
    inputs += [(2, 3, 2), (3, 2, 2), (4, 1, 2)]
    inputs += [(n, r, 1, True) for n in (3, 5, 9) for r in (1, 3)]
    print("Exact increment, last-vertex slice and local test verified on",
          sum(increments(*args) for args in inputs), "tuples.")
    from itertools import permutations
    for G, m in [(list(permutations(range(2))), 8),
                 (list(permutations(range(3))), 6),
                 ([tuple((a*i+b) % 4 for i in range(4))
                   for a in (1, -1) for b in range(4)], 4)]:
        count, incl = mixed(G, m)
        print("Old group order", len(G), "new degree", m,
              "checked", count, "subgroups and", incl, "proper inclusions.")
