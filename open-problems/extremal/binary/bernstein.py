"""Exact Bernstein certificate. Python 3 standard library only."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from functools import lru_cache

B = Q(13863, 10000)
def rectangular(w0, w1, h):
    def value(x, y):
        W, s = w0 + (w1-w0)*x, h*y
        v = Q(5,12) - s*s/8 - s**3/24
        return 1-4*W*(B*(1-W)**2 + (2*W*(1-W)+W**2*s)*v)
    return value

def triangular(r):
    def value(x, y, z):
        s = 1-Q(3,10)*x
        c = (1-s)*z
        d = (s-2*c)*y
        a, b = (s+d)/2, (s-d)/2
        v = Q(5,12) - sum(m*m/4+m**3/6 for m in (a,b,c))
        sQ = a*s*s/(2*s-1)-a*a
        P = (1+r)**3-4*B*r*r-4*(2*r+s)*v+4*(b-c)*(1-2*r/s)*(v-sQ)
        return s*(2*s-1)*P-(r+x+y*y)/1000
    return value

@lru_cache(None)
def inverse(n):
    rows = []
    for i in range(n+1):
        x = Q(i,n)
        rows.append([comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1)]
                    +[Q(i == j) for j in range(n+1)])
    for i in range(n+1):
        d = rows[i][i]
        rows[i] = [t/d for t in rows[i]]
        for j in range(n+1):
            if i != j:
                rows[j] = [a-rows[j][i]*b for a,b in zip(rows[j],rows[i])]
    return [r[n+1:] for r in rows]

def check(fun, degrees, parts, strict):
    keys = list(product(*(range(n+1) for n in degrees)))
    vals = []
    for box in product(*(range(k) for k in parts)):
        table = {}
        for key in keys:
            point = [Q(b*n+i,n*k) for b,n,i,k in zip(box,degrees,key,parts)]
            table[key] = fun(*point)
        for h,n in enumerate(degrees):
            inv = inverse(n)
            table = {key:sum(inv[key[h]][i]*table[key[:h]+(i,)+key[h+1:]]
                             for i in range(n+1)) for key in keys}
        vals.extend(table.values())
    if min(vals)<0 or (strict and min(vals)==0):
        raise ArithmeticError(min(vals))
    print(degrees, parts, len(vals), 'coefficients, minimum', min(vals),
          'zeros', vals.count(0))

if __name__ == '__main__':
    check(rectangular(0,Q(11,40),1), (3,4), (1,1), True)
    check(rectangular(Q(17,20),1,Q(7,10)), (3,4), (1,1), True)
    for r in (Q(0), Q(3,17)):
        check(triangular(r), (6,4,4), (4,4,2), False)
