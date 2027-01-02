#!/usr/bin/env python3
"""Finite diagnostics for dyadic.tex. Python standard library only."""
from itertools import product


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def residues():
    leading = reductions = cubics = 0
    for f, modulus in [(2, 7), (4, 19), (6, 67), (8, 283)]:
        n = 1 << f
        F = range(n)

        def mul(x, y):
            a = 0
            while y:
                if y & 1:
                    a ^= x
                x <<= 1
                if x >= n:
                    x ^= modulus
                y >>= 1
            return a

        M = [[mul(x, y) for y in F] for x in F]
        assert all(len(set(M[x])) == n for x in range(1, n))
        inv = [0] + [M[x].index(1) for x in range(1, n)]
        sq = [M[x][x] for x in F]
        trace = []
        for x in F:
            u, t = x, 0
            for _ in range(f):
                t ^= u
                u = sq[u]
            assert u == x and t in (0, 1)
            trace.append(t)
        zs = [x for x in F if sq[x] == x ^ 1]
        assert len(zs) == 2

        # The two leading comparisons and all six nonconstant triples.
        for r in range(2, n):
            for w in range(1, n):
                leading += 1
                assert ((M[sq[w]][sq[r]] == 1 ^ r and
                         M[sq[w]][sq[inv[r]]] == 1 ^ inv[r])
                        == (r in zs and w == 1))
        for z in zs:
            Z = sq[z]
            good = set(product(F, repeat=2))
            for j, u, v in product(range(2), repeat=3):
                if u or v:
                    good &= {(u ^ M[v][sq[t]] ^ t ^ j,
                              v ^ M[u][M[Z][sq[t]]] ^ M[z][t] ^ j)
                             for t in F}
            assert good == {(0, 1), (1, 0)}
            images = []
            for i in [0, 1]:
                plane = []
                for l in F:
                    m = sq[l]
                    p = M[Z][l] ^ M[Z ^ M[i][z]][m] ^ M[1 ^ M[i][Z]][sq[m]]
                    q = M[z][l] ^ M[1 ^ M[i][Z]][m] ^ M[Z ^ M[i][z]][sq[m]]
                    plane.append((p << f) ^ q)
                    if l:
                        t = inv[l] ^ z
                        assert p ^ M[sq[t]][p ^ q] == t ^ i
                        assert p ^ q ^ M[M[Z][sq[t]]][p] == 1 ^ M[z][t] ^ i
                    reductions += 1
                assert len(set(plane)) == n and rank(plane) == f
                images.append(set(plane))
            assert len(images[0] & images[1]) == 4
            assert all(trace[M[Z][d ^ sq[d]]] == trace[d] for d in F)

            # Enumerate cubic fibers once for every k. Each nonzero
            # right side appears on each side as nu varies.
            sums = [set() for _ in F]
            for k in F:
                fiber = [[] for _ in F]
                for x in F:
                    fiber[M[x][sq[x ^ k]]].append(x)
                for nu in range(1, n):
                    both, b = [], 0
                    for y in (M[nu][z], M[nu][Z]):
                        r = fiber[y]
                        q = [inv[x ^ k] for x in r]
                        assert len(r) in (0, 1, 3)
                        assert rank(r) == rank(q) == len(r).bit_length()
                        both.extend(q)
                        b += rank(r)
                    assert rank(both) == b
                    sums[nu].add(b)
                    cubics += 1
            if f == 2:
                assert sums[1] == {0, 2}
                assert sums[z] == sums[Z] == {1, 2}
    print("Leading comparisons, reduced coordinates, paired cubic fibers:",
          leading, reductions, cubics)


def small_breaks():
    # K = Q2(pi), pi^e = 2. Integers are tuples in the power basis
    # reduced modulo pi^(2e+1). For i>0 the coefficient is mod 4.
    cases = 0
    for e in range(2, 8):
        def el(bits):
            return tuple(sum(((bits >> (j * e + i)) & 1) << j
                             for j in range(3)) for i in range(e))

        def mul(x, y):
            a = [0] * e
            for i, u in enumerate(x):
                for j, v in enumerate(y):
                    if i + j >= e:
                        a[i+j-e] += 2*u*v
                    else:
                        a[i+j] += u*v
            return tuple(v % (4 if i else 8) for i, v in enumerate(a))

        def add(*xs):
            return tuple(sum(v) % (4 if i else 8)
                         for i, v in enumerate(zip(*xs)))

        one, pi = el(1), el(2)
        squares = {mul(el(t), el(t)) for t in range(1, 1 << (e+1), 2)}
        assert len(squares) == 1 << (e-1)

        # Label all classes in U_(e+1) by cosets of actual unit squares.
        lookup = {}
        reps = []
        for j in range(1 << e):
            x = el(1 + (j << (e+1)))
            if x not in lookup:
                for s in squares:
                    lookup[mul(x, s)] = len(reps)
                reps.append(x)
        h = (e+1)//2
        assert len(reps) == 2 << (e-h)
        top = lookup[el(1 + (1 << (2*e)))]
        assert top

        def section(c):
            good = set()
            for j in range(1, 1 << e, 2):
                t = el(j)
                qt2 = mul(mul(t, add(one, mul(pi, t))), add(t, mul(pi, c)))
                assert (qt2 in lookup) == ((j - 1) % (1 << h) == 0)
                if qt2 in lookup:
                    good.add(lookup[qt2])
            assert len(good) * 2 == len(reps)
            assert all(lookup[mul(reps[g], reps[top])] not in good
                       for g in good)
            return good

        for r in range(e+1, 2*e):
            if r % 2 == 0:
                continue
            j = (r - 1)//2
            choices = [section(one), section(el(1 + (1 << (2*e-1-j))))]
            for i in range(1 << (2*e-r)):
                w = el(1 + (1 << r) + (i << (r+1)))
                ok = []
                for good in choices:
                    shifted = {lookup[mul(w, reps[g])] for g in good}
                    if good & shifted:
                        assert set(range(len(reps))) - good - shifted
                        ok.append(1)
                assert ok
                cases += 1
    print("Small-break unit inputs with equal-plane construction:", cases)


def cubic_fields():
    # K = Q2(zeta,pi), zeta^2+zeta+1=0, nu*pi^3=2,
    # nu in {1,zeta,zeta^2}. Compute in O_K/pi^7. Coefficients
    # in the basis 1,pi,pi^2 are mod 8,4,4 respectively.
    def code(a, b):
        return a % 8 + 8*(b % 8)

    A, M, N = [], [], []
    for i in range(64):
        a, b = i % 8, i // 8
        N.append(code(-a, -b))
        A.append([code(a+j % 8, b+j//8) for j in range(64)])
        M.append([code(a*(j % 8) - b*(j//8),
                       b*(j % 8)+(a-b)*(j//8)) for j in range(64)])
    one, two, pi, z = (1, 0, 0), (2, 0, 0), (0, 1, 0), (8, 0, 0)
    digs = (0, 1, 8, code(-1, -1))

    def add(x, y):
        return A[x[0]][y[0]], A[x[1]][y[1]] & 27, A[x[2]][y[2]] & 27

    def neg(x):
        return N[x[0]], N[x[1]] & 27, N[x[2]] & 27

    def sub(x, y):
        return add(x, neg(y))

    def mod4(x):  # modulo pi^4
        return x[0] & 27, x[1] & 9, x[2] & 9

    def residue(x):
        return x[0] & 9

    def reps(count):
        for j in range(4**count):
            d = [digs[(j >> (2*i)) & 3] for i in range(count)]
            d.extend([0]*(7-len(d)))
            yield tuple(code(sum((d[l] % 8) << (l//3) for l in range(i, count, 3)),
                             sum((d[l]//8) << (l//3) for l in range(i, count, 3)))
                        for i in range(3))

    # Generate representatives by powers of 2 in each basis coordinate.
    D = list(reps(1))
    R = list(reps(4))
    X = [x for x in reps(5) if residue(x) == 9]
    assert len(X) == 256
    num_curves = num_classes = witnesses = 0
    for nu in [one, z, neg(add(one, z))]:
        carry = M[2][M[nu[0]][nu[0]]]

        def mul(x, y):
            a, b, c = x
            l, m, n = y
            return (A[M[a][l]][M[carry][A[M[b][n]][M[c][m]]]],
                    A[A[M[a][m]][M[b][l]]][M[carry][M[c][n]]] & 27,
                    A[A[M[a][n]][M[b][m]]][M[c][l]] & 27)

        def sq(x):
            return mul(x, x)

        def inv(x):
            y = sq(x)
            for _ in range(3):
                y = mul(y, sub(two, mul(x, y)))
            assert mul(x, y) == one
            return y

        assert mul(nu, mul(pi, sq(pi))) == two
        unit_squares = {sq(x) for x in R if residue(x)}
        assert len(unit_squares) == 96
        discr = set()
        for v in reps(2):
            lam = sub(mul(sq(pi), v), one)
            w = add(one, mul(two, lam))
            if w in discr:
                continue
            discr.update(mul(w, y) for y in unit_squares)
            num_classes += 1
            t = z
            for _ in range(3):
                t = neg(mul(lam, add(one, sq(t))))
            assert t == neg(mul(lam, add(one, sq(t))))
            # N(1+u*(sqrt(w)-1)/pi) modulo pi^4. A unit in L is a
            # base unit times such an element, since this is an Eisenstein basis.
            reductions = {mod4(y) for y in unit_squares}
            norms = set()
            for u in R:
                norm = sub(sub(one, mul(mul(nu, sq(pi)), u)),
                           mul(mul(nu, pi), mul(lam, sq(u))))
                norms.update(mod4(mul(norm, y)) for y in reductions)
            assert len(norms) == 96
            dist = set()
            parameters = set()
            for E in D:
                bits = set()
                for d in [D[0], z]:
                    m = add(mul(sq(pi), E), mul(two, d))
                    a = sub(m, one)
                    b = add(add(lam, mul(mul(pi, sq(nu)), sq(E))),
                            mul(two, add(mul(mul(sq(pi), E), d), sq(d))))
                    assert mul(two, sub(b, lam)) == sq(m)
                    seen = set()
                    for u in D:
                        h = mul(pi, u)
                        ap = add(a, mul(two, h))
                        bp = add(b, mul(two, add(mul(m, h), sq(h))))
                        mm = add(mul(sub(one, mul(two, t)), ap), mul(t, bp))
                        ll = add(bp, mul(mul(two, lam), mul(t, ap)))
                        mi = inv(mm)
                        root = mul(sub(mul(t, b), a), mi)
                        other = mul(mul(t, sub(mul(mm, b), mul(a, ll))), sq(mi))
                        mm0 = add(mul(sub(one, mul(two, t)), a), mul(t, b))
                        C = mul(mul(t, b), inv(mm0))
                        k = sub(sq(z), C)[1] & 9
                        parameters.add(k)
                        assert mod4(root) == mod4(neg(one))
                        assert mod4(other) == mod4(sq(C))
                        bit = int(mod4(mul(a, mi)) not in norms)
                        seen.add(bit)
                        full, dim = True, 0
                        for twist, delta in [(one, z), (w, sq(z))]:
                            aa, cc = mul(twist, root), mul(twist, other)
                            leading = set()
                            for x in X:
                                xa, xc = sub(x, aa), sub(x, cc)
                                if mul(mul(x, xa), xc) not in unit_squares:
                                    continue
                                witnesses += 1
                                leading.add(sub(x, sq(z))[1] & 9)
                                assert mod4(x) in norms
                                if mod4(xa) not in norms:
                                    full = False
                            expected = {residue(y) for y in D
                                        if residue(mul(y, sq(add(y, (k, 0, 0)))))
                                        == residue(mul(nu, delta))}
                            assert leading == expected
                            dim += rank(leading)
                        if full:
                            bits.add(bit)
                            dist.add(dim)
                        num_curves += 1
                    assert len(seen) == 1
                assert len(bits) == 2
            assert len(parameters) == 4
            assert dist == ({0, 2} if nu == one else {1, 2})
        assert len(discr) == 8*96
    print("Cubic fields, boundary classes, witness curves, singular lifts:",
          3, num_classes, num_curves, witnesses)


def cross():
    # The sign in the difference matters if (w,-1) is nontrivial.
    tests = sensitive = 0
    for p in (2, 3, 5, 7, 11):
        def cl(t):
            assert t
            j = 0
            while t % p == 0:
                t //= p
                j ^= 1
            if p == 2:
                return j, ((t-1)//2) & 1, ((t*t-1)//8) & 1
            return j, int(pow(t, (p-1)//2, p) != 1), 0

        def symbol(x, y):
            a, b, c = cl(x)
            d, e, f = cl(y)
            if p == 2:
                return (b*e+a*f+c*d) & 1
            return (a*d*((p-1)//2)+a*e+b*d) & 1

        for a, b in [(1, 2), (-4, 17), (8, -8), (2, -3), (3, 11)]:
            def H(x):
                return x*(x-a)*(x-b)
            xs = [x for x in range(-48, 49) if H(x)]
            for x in xs:
                if cl(H(x)) != (0, 0, 0):
                    continue
                for y in xs:
                    w = H(y)
                    if cl(w) == (0, 0, 0):
                        continue
                    cup = sum(symbol(x-r, w*(y-r)) for r in (0, a, b)) & 1
                    assert cup == symbol(w, x-y)
                    sensitive += cup != symbol(w, y-x)
                    tests += 1
    assert sensitive
    print("Hilbert cross pairings, sign-sensitive cases:", tests, sensitive)


if __name__ == '__main__':
    residues()
    small_breaks()
    cubic_fields()
    cross()
