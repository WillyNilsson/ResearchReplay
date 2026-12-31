"""Replay Section 4.1 of loewy.pdf with standard Python.

The uniform estimates below are rational bounds. Root samples illustrate
the proof and do not replace the analytic argument on the full loop.
"""

from cmath import exp
from fractions import Fraction as Q
from math import cos, sin, tau


def require(condition):
    if not condition:
        raise ArithmeticError('quintic check failed')


def p(x):
    return x * ((x-1)**2 + 1)**2


def dp(x):
    return ((x-1)**2 + 1) * (5*x*x - 6*x + 2)


def ddp(x):
    return 20*x**3 - 48*x**2 + 48*x - 16


def exact_bounds():
    delta = Q(1, 10)
    r = Q(1, 10)
    radius = Q(1, 2) + r
    # |1+i| < 3/2 and |cos(theta)+sin(theta)| < 2.
    error = (delta*(10*radius**3 + 2*radius)
             + 6*delta**2*radius**4 + delta**3*radius**5)
    lower = 4*Q(7, 5)*r*(1-r)  # |1+i| > 7/5
    require(error < Q(35, 100) < Q(1, 2) < lower)
    require(5*(Q(3, 5))**2 - 6*Q(3, 5) + 2 == Q(1, 5) > 2*delta**2)
    require(ddp(Q(4, 5)) == Q(48, 25))
    require(ddp(0) < 0 < ddp(1))
    print('Uniform bounds on the scaled circles')
    print(f'  main term > {lower}, error <= {error}')


def upper(theta, sign):
    center = 1+1j + sign*0.05*exp(0.5j*theta)
    x = center
    a = 0.01*(cos(theta)+sin(theta))
    b = -0.02*sin(theta)
    for _ in range(10):
        x -= (p(x)+a*x+b)/(dp(x)+a)
    require(abs(x-center) < 0.01)
    require(abs(p(x)+a*x+b) < 1e-12)
    return x


def main():
    exact_bounds()
    lo, hi = 0., 1.
    for _ in range(56):
        x = (lo+hi)/2
        if ddp(x) <= 0:
            lo = x
        else:
            hi = x
    print(f'Fixed marks at {lo:.10f} and 0.8')
    steps = 720
    rows = []
    for j in range(steps+1):
        angle = tau*j/steps
        rows.append((upper(angle, -1), upper(angle, 1)))
    require(max(abs(x-y) for x, y in zip(rows[0], reversed(rows[-1]))) < 1e-12)
    print('Upper roots along the loop')
    for j in range(0, steps+1, steps//4):
        print(f'  {j//2:3d} degrees   {rows[j][0]:.7f}   {rows[j][1]:.7f}')


if __name__ == '__main__':
    main()
