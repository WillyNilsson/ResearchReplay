"""Small exact checks for suspension.tex. Python 3, no dependencies.

The ranks over a prime field certify maximal rank of the displayed integer
matrices in characteristic zero. Geometry is outside the scope of this test.
"""

from itertools import product


def add(u, v, scale=1):
    out = u.copy()
    for i, a in v.items():
        out[i] = out.get(i, 0) + scale * a
        if not out[i]:
            del out[i]
    return out


def combine(columns, vector):
    out = {}
    for i, a in vector.items():
        out = add(out, columns[i], a)
    return out


def rank(columns, p=1009):
    pivots = {}
    for row in columns:
        work = {i: x % p for i, x in row.items() if x % p}
        while work:
            i = min(work)
            x = work[i]
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = {j: (y * inv) % p for j, y in work.items()}
                break
            for j, y in pivots[i].items():
                work[j] = (work.get(j, 0) - x * y) % p
                if work[j] == 0:
                    del work[j]
    return len(pivots)


def operators(center, length, size):
    # q = 4. A homogeneous string tensored with a unipotent Jordan block.
    f, n = {}, {}
    for i, j in product(range(length), range(size)):
        col = (i, j)
        x = 2 ** (center - length + 1 + 2 * i)
        f[col] = {col: x}
        if j:
            f[col][i, j - 1] = x
        n[col] = {(i - 1, j): 1} if i else {}
    for col in f:
        assert not add(combine(n, f[col]), combine(f, n[col]), -4)
    return f, n


def left(a, ij):
    i, j = ij
    return {(r, j): v for r, v in a[i].items()}


def right(ij, a):
    i, j = ij
    return {(i, c): v[j] for c, v in a.items() if j in v}


def gap_check(l, n, s, t):
    fb, nb = operators(11, l, s)
    fp, np = operators(12, n, t)
    cells = list(product(fb, fp))
    # d0(U) = (U F_P - F_B U, U N_P - N_B U).
    # d1(X,Z) = 4 (F_B Z + X N_P) - N_B X - Z F_P.
    coboundaries = []
    cocycle_equations = {}
    for ij in cells:
        x = add(right(ij, fp), left(fb, ij), -1)
        z = add(right(ij, np), left(nb, ij), -1)
        col = {(0, i): a for i, a in x.items()}
        col.update({(1, i): a for i, a in z.items()})
        coboundaries.append(col)
        cocycle_equations[0, ij] = add(
            add({}, right(ij, np), 4), left(nb, ij), -1)
        cocycle_equations[1, ij] = add(
            add({}, left(fb, ij), 4), right(ij, fp), -1)
    assert all(not combine(cocycle_equations, c) for c in coboundaries)
    assert rank(coboundaries) == len(cells)
    assert rank(cocycle_equations.values()) == len(cells)


def central_check(l, r):
    # In a length-l string of center d+r tensored with Sym^n of a Tate
    # curve, the alternating diagonal lies at weight (d+n)+1.
    n = r + l - 2
    v = {}
    for i in range(l):
        j = l - 1 - i
        assert 0 <= j <= n and r - l + 1 + 2 * i + 2 * j == n + 1
        if i:
            v = add(v, {(i - 1, j): (-1) ** i})
        if j:
            v = add(v, {(i, j - 1): (-1) ** i})
    assert not v


def radical_check(k):
    # Use m=k. The second entry of each basis label is its string index.
    basis = list(product(range(2), range(k + 1)))
    c = {(0, i) for i in range(k)}

    def pair(x, y):
        a, i = x
        b, j = y
        return (b - a) * (-1) ** (i if a == 0 else j) if min(i, j) >= 0 and i + j == k else 0

    def lower(x):
        return x[0], x[1] - 1

    for x, y in product(basis, repeat=2):
        assert pair(x, y) + pair(y, x) == 0
        assert pair(lower(x), y) + pair(x, lower(y)) == 0
        if pair(x, y):
            assert x[1] + y[1] == k
    perp = {x for x in basis if all(pair(x, y) == 0 for y in c)}
    assert c <= perp and perp - c == {(0, k), (1, 0)}
    assert all(lower(x) in c or x[1] == 0 for x in perp - c)
    if k == 1:
        assert pair((0, 1), (0, 0)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    gaps = list(product(range(1, 10), range(1, 10), (1, 2), (1, 2)))
    for params in gaps:
        gap_check(*params)
    central = list(product(range(1, 30), repeat=2))
    for params in central:
        central_check(*params)
    defects = list(range(1, 64, 2))
    for k in defects:
        radical_check(k)
    print(f"{len(gaps)} extensions, {len(central)} central vectors, "
          f"{len(defects)} hyperbolic reductions passed.")
