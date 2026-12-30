"""Exact checks for the middle-third supports. Only Python's standard library is needed.

An indicator factoring through moduli d and e also factors through gcd(d,e):
any two unit classes agreeing there have a common unit lift modulo lcm(d,e).
Thus comparison within the same least modulus suffices. For each d the code
computes its least modulus by brute descent before checking its predicted value.
"""

from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt
from sys import argv


def divisors(n):
    small = [k for k in range(1, isqrt(n)+1) if n % k == 0]
    return small + [n // k for k in small[::-1] if k*k != n]


def least_level(d, values):
    for n in divisors(d):
        image = {}
        for a, fx in values.items():
            if image.setdefault(a % n, fx) != fx:
                break
        else:
            return n, image
    raise AssertionError(d)


def multipliers(n, first, second):
    if sum(first.values()) != sum(second.values()):
        return []
    # An invertible multiplier carries the support into the other support
    # precisely when it carries it onto it, since their sizes agree.
    supp = [x for x in first if first[x]]
    return [c for c in first if all(second[c*x % n] for x in supp)]


def check(limit):
    constant = {False: [], True: []}
    by_level = defaultdict(list)
    for d in range(2,limit+1):
        values = {x: d < 3*x < 2*d for x in range(1,d) if gcd(x,d)==1}
        n, image = least_level(d, values)
        if n == 1:
            constant[image[0]].append(d)
            continue
        assert n == (d//2 if d%4 == 2 else d), (d,n)
        assert multipliers(d, values, values) == [1, d-1], d
        by_level[n].append((d,image))
    assert constant == {False:[3,4,6,10], True:[2]}
    exceptional = {}
    tested = 0
    for n, items in by_level.items():
        for (d,f), (e,g) in combinations(items,2):
            tested += 1
            matches = sorted(multipliers(n, f, g))
            if matches:
                exceptional[d,e] = matches
    assert exceptional == {(7,14):[3,4], (9,18):[4,5]}
    print("Denominators tested", (2,limit))
    print("Empty supports", constant[False], "Full supports", constant[True])
    print("Nonconstant supports with stabilizer exactly ±1", limit-6)
    print("Pairs of distinct denominators at a common nonconstant level", tested)
    print("Exceptional pairs and multipliers modulo the smaller denominator", exceptional)


if __name__ == "__main__":
    limit = int(argv[1]) if len(argv) > 1 else 2048
    if limit < 18:
        raise ValueError("Choose an upper bound of at least 18.")
    check(limit)

