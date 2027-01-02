"""Finite checks for the transverse corank-two projection model.

The checks enumerate rational points and tangent directions in small
characteristics. They do not prove a global geometric statement.
"""

from collections import defaultdict
from itertools import combinations, product


def unit_vector(v, p):
    s = next(x for x in v if x % p)
    inverse = pow(s, -1, p)
    return tuple((x*inverse) % p for x in v)


def plucker_points(p):
    """Enumerate all two-planes by reduced row echelon forms."""
    for i, j in combinations(range(5), 2):
        free = [(0, h) for h in range(i+1, 5) if h != j]
        free += [(1, h) for h in range(j+1, 5)]
        for data in product(range(p), repeat=len(free)):
            a = [[0]*5, [0]*5]
            a[0][i] = a[1][j] = 1
            for (row, h), x in zip(free, data):
                a[row][h] = x
            yield tuple((a[0][u]*a[1][v] - a[0][v]*a[1][u]) % p
                        for u, v in combinations(range(5), 2))


def relations(point, p):
    """Cone equations in the chart coordinates of the paper."""
    eps, a, b, c, d, e, f, w3, neg_w2, w1 = point
    w2 = -neg_w2
    return tuple(x % p for x in (
        b*f - c*e - eps*w1, c*d - a*f - eps*w2, a*e - b*d - eps*w3,
        a*w1 + b*w2 + c*w3, d*w1 + e*w2 + f*w3))


def retained(point, rows, p):
    """Keep u,W,epsilon and the indicated rows applied to (x,y)."""
    eps, a, b, c, d, e, f, w3, neg_w2, w1 = point
    return unit_vector((b-f, c, d, e-a, w1, -neg_w2, w3, eps)
                       + tuple(r*a+s*f for r, s in rows), p)


def check_projection(p):
    points = list(plucker_points(p))
    count = (p**5-1)*(p**4-1)//((p**2-1)*(p-1))
    assert len(set(points)) == len(points) == count
    assert all(not any(relations(point, p)) for point in points)
    # When the retained rows have rank two the projection is injective.
    assert len({retained(point, [(1, 0), (0, 1)], p)
                for point in points}) == count
    tested = 0
    for r, s in [(1, v) for v in range(p)] + [(0, 1)]:
        # Project from the line of bivectors with x=-s and y=r.
        center = (0, -s, r, 0, 0, -s, r, 0, 0, 0)
        q_center = relations(center, p)
        assert any(q_center)
        fibers = defaultdict(list)
        for point in points:
            key = retained(point, [(r, s)], p)
            # Polarization works in characteristic 2 as well.
            secant = tuple(a+b for a, b in zip(point, center))
            tangent = relations(secant, p) == q_center
            fibers[key].append(tangent)
        assert max(map(len, fibers.values())) == 2
        # A tangent line cannot contain a second point.
        assert all(not any(v) for v in fibers.values() if len(v) == 2)
        ramified = sum(v == [True] for v in fibers.values())
        split = sum(len(v) == 2 for v in fibers.values())
        # The double-point preimage is a smooth split quadric Q^4, and
        # the ramification section is a smooth quadric Q^3.
        assert ramified + 2*split == (p*p+1)*(p*p+p+1)
        assert ramified == p**3+p*p+p+1
        tested += len(points)
    print("p=%d, planes=%d, rank-one centers=%d, split pairs/center=%d,"
          " tangent points/center=%d" % (p, count, p+1, split, ramified))
    return tested


def checked_products(p):
    """Check the proposed free rank-three algebra over the center.

    Tuples encode multiplication by x and y in basis (1,x,y).
    Associativity reduces to the two products involving x^2*y and y^2*x.
    """
    for b, e, f, h in product(range(p), repeat=4):
        x2 = (f*b, -h, f)
        y2 = (e*h, e, -b)
        xy = (e*f, 0, 0)
        x2_y = (x2[1]*xy[0] + x2[2]*y2[0],
                x2[2]*y2[1], x2[0] + x2[2]*y2[2])
        y2_x = (y2[2]*xy[0] + y2[1]*x2[0],
                y2[0] + y2[1]*x2[1], y2[1]*x2[2])
        assert tuple(u % p for u in x2_y) == (0, e*f % p, 0)
        assert tuple(u % p for u in y2_x) == (0, 0, e*f % p)
    return p**4


if __name__ == "__main__":
    projections = sum(check_projection(p) for p in (2, 3, 5))
    products = sum(checked_products(p) for p in (2, 3, 5))
    print("passed: %d projection samples and %d rank-three algebras"
          % (projections, products))

