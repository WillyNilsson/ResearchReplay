#!/usr/bin/env python3
"""Exact checks for the elliptic examples and the two filtration costs.

Represent Q[t]/(t^3-2) by coefficient triples. L = alpha + t beta
is the holomorphic basis element, beta the complementary quotient
generator. Multiply cubics formally with external blocks identified,
so only nonvanishing of the leading term is checked. These tests are
not tests of the geometric comparison or the transcendence input.
"""


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def times(x, y):
    terms = [0]*5
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            terms[i+j] += a*b
    return terms[0]+2*terms[3], terms[1]+2*terms[4], terms[2]


def product(f, g):
    result = [(0, 0, 0)] * (len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            result[i+j] = plus(result[i+j], times(x, y))
    return result


def dx(f):
    return [tuple((i+1)*v for v in x) for i, x in enumerate(f[1:])]


def order(f):
    return next((j for j, x in enumerate(f) if any(x)), 10**6)


def threshold(a, orders):
    # Read directly from the permitted set of (s,j), by exhaustive search.
    for P in range(2, 128):
        for s in range(a):
            if orders[s] < a-s:
                need = a-1-s-orders[s]
                if not any(j >= need and 3*j+2*s <= P-2 for j in range(P)):
                    break
        else:
            return P
    raise AssertionError("Threshold outside tested range")



def check():
    one = (1, 0, 0)
    alpha = [(0, -1, 0), one]
    h = product(product(alpha, alpha), alpha)
    h[0] = plus(h[0], (2, 0, 0))
    assert h == [(0, 0, 0), (0, 0, 3), (0, -3, 0), one]
    count = 0
    values = set()
    for p in range(13):
        f = [one]
        for e in range(p+1):
            # p-e factors are point classes. Differentiate the e active blocks.
            g = f
            orders = []
            for s in range(p+9):
                orders.append(order(g)+p-e)
                if s <= e:
                    assert orders[-1] == p-s
                g = dx(g)
            for k in range(1, 10):
                a = p+k
                minP = threshold(a, orders)
                assert minP == 3*k-1+2*e
                # A higher derivative cannot surpass the e-th cost even
                # if its filtration index reaches the floor p-e.
                upper = [max(p-s, p-e) for s in range(a)]
                assert threshold(a, upper) == minP
                values.add(minP)
                count += 1
            f = product(f, h)
    assert 3 not in values and {2, *range(4, 28)} <= values
    print(f"Elliptic leading terms and threshold endpoints for {count} cases")


if __name__ == "__main__":
    check()
