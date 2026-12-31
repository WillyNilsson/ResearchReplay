"""Integer proof of the explicit formula upper bound for length pair (16,5).

Usage: python3 rank16.py traces16.csv
All transcendental estimates are certified by series and integer inequalities.
The input is computed by enumerate.cpp, no source tables are required.
"""
import csv
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
import sys

HALF = [58, 77, 87, 95, 99, 100, 100]
C = HALF + HALF[::-1]
N = len(C)
W = [sum(a*b for a,b in zip(C,C[j:])) for j in range(N+1)]
assert all(u >= v >= 0 for u,v in zip(W,W[1:]))
D = 31089565477825821739379299760479 * 11525305337402708832147188346510951271622089
S = 10**21
LIMIT = 1202605
GENUS = 21


def logsmall(a, b):
    """S times log(a/b) rounded downward with an explicit error."""
    assert 0 < b <= a <= 2*b
    # z = (a-b)/(a+b) in [0,1/3]. Round z*S, z^3*S, ... downward.
    # Error in each power is at most 1 + 1/9 + ... < 2.
    # Each summand before the outer factor 2 loses less than 3 units.
    top, bot = a-b, a+b
    power = S*top//bot
    x = 0
    for j in range(25):
        x += power//(2*j+1)
        power = power*top*top//(bot*bot)
    # 2*S*z^51/(51*(1-z^2)) < 1 unit.
    assert 2*S*9 < 51*8*3**51
    return 2*x, 2*x+151


L2, U2 = logsmall(2, 1)


@lru_cache(maxsize=256)
def logint(a):
    assert a >= 1
    k = a.bit_length()-1
    u,v = logsmall(a,1 << k)
    return u+k*L2, v+k*U2


def arch():
    # Machin's identity and the alternating series for arctangent.
    def atan(d,n):
        return sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))
    low = 16*atan(5,20) - 4*atan(239,7)
    high = 16*atan(5,19) - 4*atan(239,8)
    assert Q("3.14159265") < low < high < Q("3.14159266")
    # Euler's constant > H_n - log(n) - 1/(2n).
    n = 10000
    lower = sum(S//i for i in range(1,n+1)) - logint(n)[1] - S//(2*n)
    lower += logint(628318530)[0] - logint(10**8)[1]
    k = 24150927 * (S//10**7)
    assert lower > k
    # exp(1) lies between the following two rationals.
    u = sum(Q(1,factorial(i)) for i in range(26))
    v = u + Q(2,factorial(26))
    assert LIMIT-1 < u**N < v**N < LIMIT
    a = int(S/v)
    b = int(S/u)+1
    assert 0 < a < b < S//2

    def li(j):
        if j==0:
            return (314159265**2*S//(6*10**16),
                    314159266**2*S//(6*10**16)+1)
        # Each rounded term loses < 1 unit. Tail after 80 terms < 1 unit.
        assert S < 2**80
        def trunc(z):
            return sum(z**(j*h)//(S**(j*h-1)*h*h) for h in range(1,81))
        return trunc(a),trunc(b)+81

    T = [li(j) for j in range(N+1)]
    integral = sum((W[j]-W[j+1])*(T[j][1]-T[j+1][0]) for j in range(N))
    return k, integral


def profile(x):
    j,r = divmod(x,S)
    if j >= N:
        return 0
    return (S-r)*W[j]+r*W[j+1]


def powers(limit):
    sieve = bytearray(b"\1")*(limit+1)
    result = []
    for p in range(2,limit+1):
        if sieve[p]:
            if p*p<=limit:
                sieve[p*p::p] = bytes((limit-p*p)//p+1)
            q = p
            k = 1
            while q <= limit:
                result.append((q,p,k))
                q *= p
                k += 1
    return sorted(result)


def check(path):
    k0, arch_term = arch()
    prime_sum = 0
    expected = powers(LIMIT)
    with path.open(encoding="ascii",newline="") as inp:
        rows = csv.reader(inp)
        assert next(rows)==["p","k","q","trace"]
        for q,p,k in expected:
            r,s,t,a = map(int,next(rows))
            assert (t,r,s)==(q,p,k) and a*a<=4*GENUS**2*q
            low,high = logint(p)
            L,U = low*profile(k*high),high*profile(k*low)
            assert 0 <= L <= U
            prime_sum += 2*a*(L if a>=0 else U)//q
        assert next(rows,None) is None
    # The conductor is at most D. Every term is rounded outward.
    assert len(expected)==93371
    assert logint(D)[1]*10**8 < 17166754403*S
    assert arch_term*10**6 < 7859958327*S
    assert prime_sum*1000 > -6998226943*S*S
    check = W[0]*(Q("171.66754403")-42*Q("2.4150927")) + 42*Q("7859.958327") + Q("6998226.943")
    assert check < sum(C)**2 * Q("9.981848")
    numerator = S*(W[0]*(logint(D)[1]-2*GENUS*k0)+2*GENUS*arch_term) - prime_sum
    denominator = S*S*sum(C)**2
    ceiling = -((-numerator*10**6)//denominator)
    print("verified prime powers",len(expected))
    print("autocorrelation",W)
    print("denominator before scaling",sum(C)**2)
    print("archimedean integral upper / S",arch_term)
    print("prime sum lower / S^2",prime_sum)
    print("analytic rank upper, in millionths",ceiling)
    assert ceiling == 9981848
    print("With even parity, rank at most eight.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(Path(sys.argv[1]))
