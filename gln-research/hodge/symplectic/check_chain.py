"""Finite integer checks accompanying symplectic.tex. Run with Python 3."""
from math import comb, isqrt


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def dimension(r, j):
    # Integral coefficient in the Euler characteristic computation.
    chi = sum(comb(j+1, j-i) * (-(r+1))**i for i in range(j+1))
    value, rem = divmod(r**(j+1) + (-1)**j, r+1)
    assert rem == 0 and value == (-1)**j * chi
    return value


def check(r, h):
    m = 2**h-1
    B = dimension(r, m)
    e = v2(B)
    assert e == v2(r-1)+h-1 and e >= 2
    assert (r*r-1) % (1 << (h-1)) == 0
    a = [(-r)**(m-i) for i in range(m+1)]
    # Cycle and chain preserve the respective forms.
    assert all((r*a[i]+a[i-1]) % (r**(m+1)-1) == 0 for i in range(m+1))
    assert all(x % (r+1) == 1 for x in a)
    a[0] = 0
    D = r**m
    assert all((r*a[i]+a[i-1]) % D == 0 for i in range(1, m+1))
    indices = range(1, m+1, 2)
    for k in range(m+1):
        # Weights of the powers with gcd r^k recover the fixed coordinate spaces.
        weights = [x*r**k % D for x in a]
        assert weights[:k+1] == [0]*(k+1)
        assert len(set(weights)) == m-k+1
        # Independently sum the characters via prime-power Ramanujan sums.
        trace = sum((r-1)*r**(i-1) if i <= k else -r**k if i == k+1 else 0
                    for i in indices)
        assert trace == (-1)**(m+k)*dimension(r, k)
    # Verify generation and inversion of the primitive 2-primary roots.
    modulus = 2**(e+1)
    units = {sign*pow(5, i, modulus) % modulus
             for sign in (-1, 1) for i in range(2**(e-1))}
    assert units == set(range(1, modulus, 2))
    # Count subsets by dimension mod 2^e, retaining all multiplicities.
    ways = {0: 1}
    for i in indices:
        d = (r-1)*r**(i-1)
        extended = ways.copy()
        for x, n in ways.items():
            y = (x+d) % 2**e
            extended[y] = extended.get(y, 0) + n
        ways = extended
    assert sum(ways.values()) == 2**len(indices) and ways[0] == 2
    return m+1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled.")
    primes = [r for r in range(3, 202, 2)
              if all(r % a for a in range(2, isqrt(r)+1))]
    cases = [(r, h) for r in primes for h in range(2, 9)
             if (r*r-1) % 2**(h-1) == 0]
    count = sum(check(*pair) for pair in cases)
    print(f"{len(cases)} admissible (r,h) pairs. {count} trace comparisons.")
    print("All integer checks passed.")
