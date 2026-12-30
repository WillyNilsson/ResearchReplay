"""Exact controls for rank.tex and amplify.tex, using only the standard library.

Run python3 -B amplify_check.py. This tests ring identities, not specialization.
"""
from collections import defaultdict
from itertools import product
from math import comb, factorial, prod

# Index 0 is the unit, 1,2,3 are d_1,d_2,x, 4 is the point on the pair.
# Distinct elliptic divisors meet with degree 1, self-squares are zero.
def pair(a, b):
    if a == 0 or b == 0:
        return a + b
    if a == b or 4 in (a, b):
        return None
    return 4


def multiply(P, Q):
    out = defaultdict(int)
    for (a, u), x in P.items():
        for (b, v), y in Q.items():
            r = pair(a, b)
            if r is not None and not (u & v):
                out[r, u | v] += x * y
    return {k: v for k, v in out.items() if v}


def add(P, Q):
    out = P.copy()
    for k, v in Q.items():
        out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


one = {(0, 0): 1}
xi = {(3, 0): 1, (1, 0): -1, (2, 0): -1}
assert multiply(xi, xi) == {(4, 0): -2}
assert not multiply(xi, {(1, 0): 1, (2, 0): 1})


def test_pair(p):
    q = p - 1
    all_bits = (1 << q) - 1
    # Compute c(G)/c(G_relative), i.e. 1/c(E) at twist b=0.
    # An additional common twist preserves the first nonzero difference.
    output = one
    for i in range(q + 1):
        a = (-1)**(q - i) * comb(q, i)
        y = {(0, 1 << j): i for j in range(q)}
        num = add(add(one, y), {(3, 0): a})
        neg = add({k: -v for k, v in y.items()}, {(1, 0): -2*a})
        power, inverse = one, one
        for _ in range(p + 1):
            power = multiply(power, neg)
            inverse = add(inverse, power)
        assert not multiply(power, neg)
        output = multiply(output, multiply(num, inverse))
    for (r, mask), coeff in output.items():
        codim = (0, 1, 1, 1, 2)[r] + bin(mask).count("1")
        assert codim == 0 or codim >= p
    # beta must supply all q complementary elliptic generators.
    ans = (-1)**q * multiply(output, xi).get((4, all_bits), 0)
    assert ans == -2 * factorial(q)**2
    return ans


def top_control(ps, factors):
    # A mixed coefficient is allowed to be arbitrary except for its
    # contraction (2). The test enumerates every possible multidegree.
    val = 0
    count = 0
    for a in product(*(range(1 + p) for p in ps)):
        if any(0 < x < p for x, p in zip(a, ps)):
            continue
        count += 1
        test = prod(factors[p] for x, p in zip(a, ps) if x == p)
        remaining = [i for i, x in enumerate(a) if x == 0]
        if remaining:
            assert sum(a) < sum(ps)
            # Two independent directions of degree p_i per residual
            # factor, contracted by (1,-2). Choose mixed coordinates
            # freely away from the zero word. Solve one linear constraint.
            mixed = {}
            for word in product((0, 1), repeat=len(remaining)):
                if any(word):
                    mixed[word] = sum((i + 1) * (ps[i] + v)
                                      for i, v in zip(remaining, word))
            zeros = (0,) * len(remaining)
            mixed[zeros] = -sum(c * (-2)**sum(word)
                                for word, c in mixed.items())
            assert mixed and any(mixed.values())
            # Directly contract the tensor along single axes.
            for _ in remaining:
                contracted = defaultdict(int)
                for word, value in mixed.items():
                    contracted[word[1:]] += (1, -2)[word[0]] * value
                mixed = contracted
            val += test * mixed[()]
        else:
            assert sum(a) == sum(ps)
            val += test
    assert count == 2 ** len(ps)
    assert val == prod(factors[p] for p in ps) and val != 0
    return val


def main():
    factors = {p: test_pair(p) for p in range(1, 9)}
    print("Inverse Chern coefficient paired with the special test:", factors)
    ctr = 0
    for m in range(1, 5):
        for ps in product(range(1, 5), repeat=m):
            top_control(ps, factors)
            ctr += 1
    print("Independent degree lists:", ctr)
    print("Mixed list (2, 3, 4, 5) top pairing:", top_control((2, 3, 4, 5), factors))
    print("Shared-parameter diagonal control: xi squared is -2, not zero.")


if __name__ == "__main__":
    main()

