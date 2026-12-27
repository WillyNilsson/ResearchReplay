"""Enumerate the 128 states of the mixed-graph counterexample over the rationals.

The vertices 0,1,2,3,4,5 are s,t,u,v,a,b. Edge 2 is the only undirected edge.
At opening probability 9/10, the mass numerator of a state is 9^#open with
common denominator 10^7. No graph-specific formula for intersections is used.
"""
from fractions import Fraction
from itertools import product

edges = [(0, 2), (1, 3), (2, 3), (2, 4), (3, 5), (0, 4), (1, 5)]


def cluster(root, state, include_root):
    vertices = {root}
    used = set()
    while True:
        old_size = len(vertices)
        for i, (tail, head) in enumerate(edges):
            if state[i] and (tail in vertices or (i == 2 and head in vertices)):
                vertices.update((tail, head))
                used.add(i)
        if old_size == len(vertices):
            break
    return (vertices if include_root or used else set()), used


def check(include_root):
    masses = [[0, 0], [0, 0]]
    total = 0
    for state in product((False, True), repeat=len(edges)):
        mass = 9**sum(state)
        total += mass
        s, left = cluster(0, state, include_root)
        t, right = cluster(1, state, include_root)
        if s.isdisjoint(t):
            masses[int(0 in left)][int(1 in right)] += mass
    assert total == 10**7
    a, b = masses[0]
    c, d = masses[1]
    normalizer = a+b+c+d
    covariance = Fraction(b*c-a*d, normalizer**2)
    print("Count isolated roots:", include_root)
    print("Mass numerators for (X,Y,Q):", masses)
    print("P(Q) =", Fraction(normalizer, total))
    print("Cov(X,1-Y | Q) =", covariance)
    assert masses == [[100000, 243900], [243900, 810000]]
    assert covariance == Fraction(-2151279, 195384484)


if __name__ == '__main__':
    check(False)
    check(True)
