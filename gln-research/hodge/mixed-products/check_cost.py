"""Reproduce the elliptic character calculations of Sections 3.1 and 3.2.

Python 3.10+ and the standard library suffice. These are finite sign and
length checks. They say nothing about algebraicity of Hodge classes.
"""
from itertools import product, combinations


def sign(a):
    return 1 - 2 * (a.bit_count() & 1)


def characters(fields):
    """Sign patterns for negative square classes given as binary masks.

    The low bit records the sign and each higher bit is a separate prime.
    For example (-2,-3,-5,-30) gives (3,5,9,15).
    """
    assert fields and all(q > 0 and q % 2 for q in fields)
    assert len(set(fields)) == len(fields)
    rows = {tuple(sign(q & g) for q in fields)
            for g in range(1 << max(fields).bit_length())}
    return tuple(sorted(rows))


def measure(rows, m):
    w = sum(map(abs, m))
    exps = [sum(a*b for a, b in zip(row, m, strict=True)) for row in rows]
    level = max(map(abs, exps))
    assert sum(x*x for x in exps) == len(rows) * sum(y*y for y in m)
    assert w*w <= len(m)*level*level
    assert (w - level) % 2 == 0 and w >= level
    return w, level, (w - level)//2


def check_small():
    count = 0
    for n in range(1, 6):
        for fields in combinations(range(1, 16, 2), n):
            rows = characters(fields)
            assert len(rows) == 2**n or n >= 4
            largest = max(measure(rows, m)[-1] for m in product((-1, 0, 1), repeat=n))
            assert (largest == 0) == (len(rows) == 2**n)
            count += 1
    print(f"Checked {count} field lists and their signed sublists.")



def check_example():
    rows = characters((3, 5, 9, 15))
    assert len(rows) == 8
    for m in range(1, 21):
        assert measure(rows, (m, m, m, -m)) == (4*m, 2*m, m)
    print("Four-field example confirmed for m = 1 through 20.")


def check_bound(a):
    s = 1 << a
    fields = [1 + 2*i for i in range(s*s)]
    m = [sign(x & y) for x, y in product(range(s), repeat=2)]
    rows = characters(fields)
    assert len(rows) == 2*s*s
    w, level, coniveau = measure(rows, m)
    assert (w, level) == (s*s, s)
    print(f"{w} fields, length {w}, level {level}, Hodge coniveau {coniveau}")


if __name__ == "__main__":
    check_small()
    check_example()
    for a in range(1, 6):
        check_bound(a)
