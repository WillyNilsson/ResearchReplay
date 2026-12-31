"""Sanity checks for grading, filtration, and thresholds. Pure Python."""
from fractions import Fraction


def obstruction_degree(p, q, i):
    """u^(p-a) in periodic chains, then u^(p-a+1) in ordinary chains."""
    m = p + q
    a, odd = divmod(i + m, 2)
    assert odd == 0
    j = p-a
    assert p-q-2*j == i
    assert p-q-2*(j+1) == i-2
    return j+1  # exponent after quotient and shift


cases = 0
for p in range(24):
    for q in range(24):
        for i in range(-48 + ((p+q) % 2), 49, 2):
            exponents = [obstruction_degree(p,q,i), obstruction_degree(q,p,i)]
            for k in range(12):
                # S multiplies by u. Exponents >0 vanish in cyclic chains.
                assert all(j+k > 0 for j in exponents) == (abs(p-q) <= 2*k-i)
                if k and abs(p-q) == 2*k-i:
                    assert min(exponents) == 1-k
                cases += 1

for k in range(1, 21):
    r = 3*k-1
    for s in (Fraction(2*r-1,2), Fraction(r), Fraction(2*r+1,2)):
        # Membership of diag(j^(-1/r)) in ordinary and weak Schatten ideals.
        assert (s/r > 1) == (s > r)
        assert (-Fraction(1,r) <= -1/s) == (s >= r)

# Cubic example. The chosen rational class has no (0,3) or (3,0) component,
# but its (1,2) component survives. Reductions below are in Q[t]/(t^3-2).
def reduce_cubic(coeff):
    result = [0]*3
    for n, value in enumerate(coeff):
        result[n % 3] += value*2**(n//3)
    return result

assert reduce_cubic([2,0,0,-1]) == [0]*3
assert reduce_cubic([0,0,-3]) != [0]*3
assert min(obstruction_degree(1,2,-1), obstruction_degree(2,1,-1)) == 1
assert min(obstruction_degree(1,2,1), obstruction_degree(2,1,1)) == 0

print(cases, "grading and periodicity comparisons passed.")
print("Threshold endpoints and cubic obstruction degrees passed.")
