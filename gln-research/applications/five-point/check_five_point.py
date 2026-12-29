#!/usr/bin/env python3
"""Independent arithmetic checks for FivePoint.tex. Uses only the standard library.

The continuous proof in the paper does not need these checks. Part A verifies
the critical equal-capacity scalar inequality on the entire non-boundary
region using interval arithmetic. Part B checks the unequal-capacity algebra
at rational inputs, including exact boundary points. Part C verifies the
arithmetic of the support example for several graph sizes. No spectral
existence, semiring comparison, or analytic entropy claim is tested here.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


def require(condition):
    if not condition:
        raise AssertionError("arithmetic check failed")


# Part A. Here s=5/12, c=13/12. By relabeling and negation order the
# coordinates x>=y>=z with x>=-z. We need sum_{pairs} F_ij >= 6s.
# First cover max |x_i| <= 2/3 analytically. With h_i=sqrt(1-x_i^2),
# F_ij = s(h_i+h_j) + c^2 (x_i+x_j)^2 / (F_ij+s(h_i+h_j)).
# We have h_i>=.74, F_ij <= 2 sqrt(s^2+4/9) <= 1.58 by the triangle
# inequality. Use 1-h_i=x_i^2/(1+h_i) and
# sum_{i<j}(x_i+x_j)^2=sum_i x_i^2+(sum_i x_i)^2.
def central_check():
    c, s = F(13, 12), F(5, 12)
    lo, hi = F(74, 100), F(158, 100)
    require(lo**2 <= 1-F(4, 9))
    require(hi**2 >= 4*(s*s+F(4, 9)))
    require(c*c/(hi+2*s) > 2*s/(1+lo))


# All interval endpoints for x,y,z use common denominator UNIT. Each
# isqrt rounds down. The pair bound is for 12*UNIT*F_ij.
UNIT = 48*(2**18)


def pair_lower(a, b, d, e):
    abs_sum = max(a+d, 0, -b-e)
    h1 = isqrt(UNIT**2-max(a*a, b*b))
    h2 = isqrt(UNIT**2-max(d*d, e*e))
    return isqrt(169*abs_sum**2+25*(h1+h2)**2)


def resolve(ax, bx, ay, by, az, bz):
    # Tighten an enclosing box using x>=y>=z and x>=-z.
    ax = max(ax, ay, az, -bz, -by)
    by = min(by, bx)
    ay = max(ay, az, -bx)
    az = max(az, -bx)
    bz = min(bz, by, bx)
    if ax > bx or ay > by or az > bz:
        return "outside"
    # This entire box is already covered by the line-routing lemma.
    if (UNIT+ax)*(UNIT-bz) >= 625*(UNIT-ax)*(UNIT+bz):
        return "line"
    total = (pair_lower(ax, bx, ay, by)+pair_lower(ay, by, az, bz)
             +pair_lower(ax, bx, az, bz))
    if total >= 30*UNIT:
        return "bound"
    return None


def interval_check():
    central_check()
    counts = Counter()
    deepest = 0
    stack = [(0, (2*(UNIT//3), UNIT, -UNIT, UNIT, -UNIT, UNIT))]
    while stack:
        depth, box = stack.pop()
        deepest = max(deepest, depth)
        tag = resolve(*box)
        if tag:
            counts[tag] += 1
            continue
        j = max((0, 2, 4), key=lambda k: box[k+1]-box[k])
        mid = (box[j]+box[j+1])//2
        require(box[j] < mid < box[j+1])
        stack.append((depth+1, box[:j]+(mid,)+box[j+1:]))
        stack.append((depth+1, box[:j+1]+(mid,)+box[j+2:]))
    require(sum(counts.values()) == 2162)
    print("A. Critical scalar check passed. Leaves", sum(counts.values()),
          "maximum depth", deepest, dict(counts))


# Part B. Parametrize c^2-s^2=1 and x^2+h^2=1 rationally.
def capacity(t):
    c, s = (1/t+t)/2, (1/t-t)/2
    k = (c+1)/(c-1)
    return c, s, k


def coordinate(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def pair_algebra():
    ts = [F(i, 8) for i in range(1, 8)]+[F(2, 3)]
    us = [F(i, 5) for i in range(1, 11)]
    counts = Counter()
    for ti, tj, u in product(ts, ts, us):
        c, s, k = capacity(ti)
        d, w, l = capacity(tj)
        x, h = coordinate(u)
        # R(x)=1/u^2. The last choice gives equality A=K^2 B.
        v_star = u*(1+ti)/(1-ti)*(1+tj)/(1-tj)
        for v in us+[v_star, 2*v_star]:
            if v < u:
                continue
            y, g = coordinate(v)
            a, b = (1+x)*(1-y), (1-x)*(1+y)
            v2 = (c*x+d*y)**2+(s*h+w*g)**2
            require((c+d-x+y)**2-v2 ==
                    (c+1)*(d+1)*b+(c-1)*(d-1)*a-2*s*w*h*g)
            for sign in (-1, 1):
                right = (c+d-2)*(1-sign*x)*(1-sign*y)+s*w*h*g-(c-1)*(d-1)*(1-x*y)
                require(v2-(c+d-2+sign*(x+y))**2 == 2*right)
                if a <= k*l*b:
                    require(right > 0)
            if a >= k*l*b:
                # Take R(t)=R(x)/k at the right end of the feasible interval.
                rt = (1+x)/(1-x)/k
                t = (rt-1)/(rt+1)
                require(y <= t <= x and c*(x-t) >= 1-t*x and d*(t-y) >= 1-t*y)
            if a == k*l*b:
                require(v2 == (c+d-x+y)**2)
                counts["contact"] += 1
            else:
                counts["outside" if a > k*l*b else "inside"] += 1
    print("B. Rational pair identities passed.", dict(counts))


# Part C. Work directly with the extremal metric profiles and price vectors.
def support_check(m):
    c = [F(25, 24), F(25, 24), F(5, 4)]
    s = [F(7, 24), F(7, 24), F(3, 4)]
    book = [ci/si for ci, si in zip(c, s)]
    require(all(ci*ci-si*si == 1 for ci, si in zip(c, s)))
    require(sum(c)-2 == sum(s) == F(4, 3))
    require(book[0] != book[2])
    weights = [F(1, 2**(j+1)) for j in range(3*m)]
    require(sum(weights) < 1)
    require(all(a > sum(weights[i+1:]) for i, a in enumerate(weights)))
    profiles = [weights[j:j+3] for j in range(0, 3*m, 3)]
    # Construct every proposed normalized tight configuration.
    prices = [[F(0), F(0)] for _ in range(3*m)]
    dual = F(0)
    for event, mass in enumerate(weights+[1-sum(weights)]):
        demand = 8*m  # d(a,b)=2 with a 4m-bit demand.
        supply = F(0)
        for j in range(m):
            line = event//3 == j
            demand += 3*(4 if line else 2*sum(1/si for si in s))
            for i in range(3):
                r = 1 if line else book[i]
                x = (-1 if event%3 == i else 1) if line else 0
                prices[3*j+i][0] += mass*(r+x)
                prices[3*j+i][1] += mass*(r-x)
                supply += 6*c[i]*r
        require(supply == demand)
        dual += mass*demand
    for j in range(m):
        theta = sum(profiles[j])
        for i in range(3):
            a, b = prices[3*j+i]
            require(min(a, b) > 0)
            require((a+b)/2 == book[i]*(1-theta)+theta)
            require((a-b)/2 == theta-2*profiles[j][i])
        require(sum((a-b)/2 for a, b in prices[3*j:3*j+3]) == theta)
    primal = sum((a+b)*3*c[i%3] for i, (a, b) in enumerate(prices))
    require(dual == primal)
    return dual


if __name__ == "__main__":
    interval_check()
    pair_algebra()
    for m in range(1, 13):
        value = support_check(m)
        if m in (1, 2, 12):
            print(f"C. m={m}, support={3*m+1}, primal=dual={value}")
    print("All checks passed.")

