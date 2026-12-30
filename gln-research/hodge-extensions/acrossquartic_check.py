"""Independent exact tests for the shift and the common imaginary character."""
from itertools import product
from math import gcd


def field_cases():
    sets = {5: {1, 3}, 8: {1, 5}, 12: {1, 5}}
    cases = set()
    for v in range(120):
        if gcd(v, 120) != 1:
            continue
        signs = tuple(1 if v % s in reps else -1 for s, reps in sets.items())
        real = tuple(int(v % s not in (1, s-1)) for s in sets)
        assert signs[1] == signs[2] == (1 if v % 4 == 1 else -1)
        cases.add(real + signs[:2])
    assert cases == set(product((0, 1), (0, 1), (0, 1), (-1, 1), (-1, 1)))
    print("All 32 field actions have the required independent labels and signs.")


def endpoints(width):
    return [(u, v) for u, v in product(range(-width, width+1), repeat=2)
            if u+v >= 0 and (u-v) % 2 == 0]


def check_shift():
    # Allow negative one-sided maxima and arbitrary parities of the two words.
    count = spent = 0
    pairs = endpoints(12)
    for (a, b), (c, d) in product(pairs, repeat=2):
        t = (b-a)//2
        shifted = max(a+t, b-t) + max(c-t, d+t)
        joint = max(a+c, b+d)
        assert shifted == joint
        assert joint >= 0 and joint % 2 == (a+c) % 2
        assert joint == min(max(a+s, b-s) + max(c-s, d+s) for s in range(-13, 14))
        count += 1
        spent += (max(a, b) + max(c, d) > joint)
    print("Endpoint pairs tested", count, "including strict degree savings", spent)


if __name__ == "__main__":
    field_cases()
    check_shift()

