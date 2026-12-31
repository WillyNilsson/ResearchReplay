"""Finite arithmetic checks. These are not a formal verification of bar homology."""
from fractions import Fraction as F
from math import factorial
from random import Random

def trunc(x):
    return int(x)

def fractional_digit(x,n):
    t = x * 2**n
    return t - trunc(t)

def integer_digit(x,n):
    return F(trunc(x/2**n))

rng = Random(31)
for _ in range(500):
    x = F(rng.randint(-2**50, 2**50), rng.randint(1, 200))
    y = F(rng.randint(-2**50, 2**50), rng.randint(1, 200))
    q = F(rng.randint(-7,7), rng.randint(1,7))
    n = rng.randint(0,100)
    assert integer_digit(x,0) + fractional_digit(x,0) == x
    for op, scale in ((integer_digit, F(1,2)), (fractional_digit, F(2))):
        add_error = op(x+y,n)-op(x,n)-op(y,n)
        mul_error = op(q*x,n)-q*op(x,n)
        assert add_error.denominator == 1 and abs(add_error) <= 1
        assert (mul_error*q.denominator).denominator == 1
        assert abs(mul_error) <= 1+abs(q)
        jump = op(x,n+1)-scale*op(x,n)
        assert abs(jump) <= 1 and (2*jump).denominator == 1

for r in (F(1,3), F(1,2), F(1), F(3,2), F(9)):
    t = r
    for j in range(1,31):
        t = t + j*(t+1)
        assert t == factorial(j+1)*(r+1)-1

for n in range(1,20):
    values = [F(rng.randint(-9,9), rng.randint(1,13)) for _ in range(n)]
    tails = [sum(values[k:]) for k in range(n+1)]
    for k in range(n):
        assert tails[k]-tails[k+1] == values[k]
print("Digit, tail and growth checks passed.")
