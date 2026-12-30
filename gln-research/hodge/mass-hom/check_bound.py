"""Exact sample calculations for the planar part of Section 4. Python 3.10+."""
from itertools import product
from math import gcd


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def check():
    # P = Z(F) and Q = -Z(A) are the two exterior vectors of the sector.
    # After an overall sign, a child is b*P+a*Q. Check all integral sites
    # interior to each parallelogram in the finite family below.
    sources = [(1, 0), (0, 1), (3, 4), (5, 0), (-4, 3)]
    weights = [(1, 2), (3, 5), (4, 5)]
    counts = dict(cones=0, splits=0, large=0, small=0, parallel=0)
    for (p, q), A, (u, v) in product(product(range(-10, 11), repeat=2),
                                    sources, weights):
        P = p, q
        if not (p or q) or dot(A, P) <= 0:
            continue
        Q = -A[0], -A[1]
        M2 = dot(P, P)
        R2 = dot(A, A)
        if dot(A, P)**2*v*v < M2*R2*u*u:
            continue
        D = det(P, Q)
        if not D:
            counts["parallel"] += 1
            continue
        counts["cones"] += 1
        D0 = abs(D)
        sign = D//D0
        total = 0
        ends = []
        for x, y in zip(P, Q):
            ends.append(range(min(0, x)+min(0, y), max(0, x)+max(0, y)+1))
        for C in product(*ends):
            a = sign*det(P, C)
            b = sign*det(C, Q)
            if not (0 < a < D0 and 0 < b < D0):
                continue
            assert tuple(b*x+a*y for x, y in zip(P, Q)) == tuple(D0*z for z in C)
            C2 = dot(C, C)
            # Here c=u/v. Use R=|Z(A)|, pointwise for each fixed source.
            if b*b*M2*u*u >= R2*D0*D0*v*v:
                # Check |C| <= b|P|/D0-c*a|A|/(2D0) by squaring twice.
                B = 2*v*b
                L = u*a
                z = B*B*M2+L*L*R2-(2*v*D0)**2*C2
                assert z >= 0 and z*z >= 4*B*B*L*L*M2*R2
                assert C2 < M2
                counts["large"] += 1
            else:
                assert C2*u*u <= R2*(v+u)**2
                assert b*b*M2*R2 >= D0*D0*det(A, C)**2
                assert abs(det(A, C)) >= 1
                counts["small"] += 1
            total += 1
        # Pick's theorem for the open parallelogram.
        assert total == D0-gcd(*P)-gcd(*Q)+1
        counts["splits"] += total
    assert min(counts.values()) > 0
    assert counts["large"]+counts["small"] == counts["splits"]
    print(counts)


if __name__ == "__main__":
    check()
