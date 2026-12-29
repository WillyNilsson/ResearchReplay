"""Finite consistency checks for Three ways to detect a product.

Run with python3 check_triples.py. Uses only integer arithmetic. These
calculations do not verify the geometry or the perverse sheaf arguments.
"""
from itertools import combinations, product


if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")


def grid():
    points = list(product(range(3), repeat=2))
    forms = [(1, 0), (0, 1), (1, 1), (1, 2)]
    for a, b in forms:
        labels = {((a*i+b*j) % 3, (b*i-a*j) % 3) for i, j in points}
        assert labels == set(points)
    faces = set()
    for i, j in points:
        top = ((i+1) % 3, (j+1) % 3)
        for k in [((i+1) % 3, j), (i, (j+1) % 3)]:
            face = frozenset(((i, j), top, k))
            assert {sum(pt) % 3 for pt in face} == {0, 1, 2}
            faces.add(face)
    assert len(faces) == 18

    # In Z[zeta], encode a+b*zeta by (a,b), with zeta^2+zeta+1=0.
    z = [(1, 0), (0, 1), (-1, -1)]

    def square(x):
        a, b = x
        return (a*a-b*b, 2*a*b-b*b)

    def sub(x, y):
        return tuple(a-b for a, b in zip(x, y))

    for v in [1, -1]:
        x, y = sub(z[v], z[0]), sub(z[-v], z[0])
        assert sub(square(x), square(y)) == tuple(3*a for a in sub(z[-v], z[v]))
        assert sub(square(x), square(y)) != (0, 0)
        assert tuple(2*(a+b) for a, b in zip(x, y)) == (-6, 0)

    # Invert the Fourier transform on each of B_0,B_1,B_2. Only (1,1,1)
    # and (2,2,2) survive rotation after removal of all zero modes.
    surviving = [t for t in product([1, 2], repeat=3) if sum(t) % 3 == 0]
    assert surviving == [(1, 1, 1), (2, 2, 2)]
    assert all(z[(-b-2*c) % 3] == (1, 0) for a, b, c in surviving)
    print("Hesse action and color checks:", len(forms), "lines,", len(faces), "faces")


def symplectic():
    # Identify the dual with the standard representation by the pairing.
    def pair(x, y):
        return (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]) % 3

    basis = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    vectors = list(product(range(3), repeat=4))
    moves = []
    for v in basis + ((1, 0, 1, 0),):
        perm = {x: tuple((a+pair(x, v)*b) % 3 for a, b in zip(x, v))
                for x in vectors}
        assert all(pair(perm[x], perm[y]) == pair(x, y) for x, y in product(basis, repeat=2))
        moves.append(perm)
    seen, pending = {basis}, [basis]
    while pending:
        t = pending.pop()
        for perm in moves:
            result = tuple(perm[v] for v in t)
            if result not in seen:
                seen.add(result)
                pending.append(result)
    assert len(seen) == 3**4 * (3**2-1) * (3**4-1)
    assert {t[0] for t in seen} == set(vectors[1:])
    print("Symplectic matrices:", len(seen), "nonzero characters:", len(vectors)-1)


def lattices():
    for j in range(-100, 101):
        rays = [(1, j), (1, j+1)]
        dual = [(j+1, -1), (-j, 1)]
        assert [[x*a+y*b for a, b in rays] for x, y in dual] == [[1, 0], [0, 1]]
        assert tuple(x+y for x, y in zip(*dual)) == (1, 0)
        lines = [(0, 1), (1, j % 3), (1, (j+1) % 3)]
        assert len(set(lines)) == 3
    count = 0
    for u in range(1, 19):
        k = 2*u
        inertia = [(2,)*k] + [tuple(int(i == j) for j in range(k)) for i in range(k)]
        for x, y in combinations(inertia, 2):
            assert x != y and x != tuple((-a) % 3 for a in y)
            count += 1
    print("Basic toric cones: 201, independent branch pairs:", count)


def classification():
    # Generate all possible constructions from block sizes at minimal dimensions.
    # m is the number hidden on every stalk, a the number recovered globally.
    made = set()
    for n in range(19):
        made.add((n, 2*n, n, n, n))
        for visible in range(n):
            made.add((n+1, 2*n, visible, n, n))
        for m in range(1, n+1):
            for a in range(m+1):
                for v in range(n-m+1):
                    u = n-m-v
                    # The first and second boundary characters on H give
                    # exactly the supports of the two proposed witnesses.
                    for x, y, target in [(1, 0, m), (0, 1, a)]:
                        required = [(-x-y*(i < a)) % 3 for i in range(m)]
                        assert required == [2]*target+[0]*(m-target)
                        assert all((2*t+2*x+2*y*(i < a)) % 3 == 0
                                   for i, t in enumerate(required))
                    made.add((n+2, 2*n+2, a+v, u+v, n))
    count = hidden = 0
    for b in range(19):
        for r in range(37):
            by_construction = {(g, s, n) for i, j, g, s, n in made if i <= b and j <= r}
            by_bounds = {(g, s, n) for n in range(min(b, r//2)+1)
                         for g, s in product(range(n+1), repeat=2)
                         if (n == g or b >= n+1)
                         and (n == s or (b >= n+2 and r >= 2*n+2))}
            assert by_bounds == by_construction
            count += len(by_bounds)
            hidden += sum(g == s == 0 and n > 0 for g, s, n in by_bounds)
    print("Feasible dimension and loss tuples:", count, "including fully hidden:", hidden)


if __name__ == "__main__":
    grid()
    symplectic()
    lattices()
    classification()
