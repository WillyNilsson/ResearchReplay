"""Exact coefficient checks for the divisor index note. No field-dependent tests."""

from fractions import Fraction as F
from itertools import permutations, product, combinations_with_replacement
from math import comb


def elementary(xs):
    a = [1]
    for x in xs:
        a = [u+x*v for u,v in zip(a+[0],[0]+a)]
    return a


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i*a*determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i,a in enumerate(rows[0]))


def eval_schur(lam, roots):
    c = elementary(roots)
    return determinant([[c[q-i+j] if 0 <= q-i+j < len(c) else 0
                          for j in range(len(lam))] for i,q in enumerate(lam)])


def flag(lam, roots):
    # Apply projective pushforward from the last flag step to the first.
    e = len(roots)
    c = elementary(roots)
    states = {(0,)*len(lam): 1}
    for l in range(len(lam),0,-1):
        fresh = {}
        for v,coef in states.items():
            for j,w in enumerate(c):
                k = v[-1] + lam[l-1] - j
                if 0 <= k < l:
                    for mask in product((0,1), repeat=l-1):
                        if sum(mask)==k:
                            nxt = tuple(x+y for x,y in zip(v,mask))
                            fresh[nxt] = fresh.get(nxt,0)+coef*w*(-1)**k
        states = fresh
    return states.get((),0)


def poly(ys):
    # Interpolate f(0),...,f(d) by Newton forward differences.
    a = [F(0)]*len(ys)
    basis = [F(1)]
    for i in range(len(ys)):
        for j,c in enumerate(basis):
            a[j] += c*ys[0]
        ys = [y-x for x,y in zip(ys,ys[1:])]
        basis = [(u-i*v)/(i+1) for u,v in zip([F(0)]+basis,basis+[F(0)])]
    return a


def main():
    count = 0
    for e in range(1,6):
        roots = [2*i+1 for i in range(e)]
        for l in range(1,5):
            for x in combinations_with_replacement(range(1,e+1),l):
                lam = x[::-1]
                assert eval_schur(lam,roots)==flag(lam,roots)
                d = sum(lam)
                a = poly([eval_schur(lam,[t+r for r in roots]) for t in range(d+1)])
                assert a[-1]==eval_schur(lam,[1]*e)
                assert all(i>0 and i.denominator==1 for i in a)
                # Split ample bundles on projective spaces
                for j in range(d+1):
                    derived = [a[i]*comb(i,j) for i in range(j,d+1)]
                    assert all(v*v>u*w for u,v,w in zip(derived,derived[1:],derived[2:]))
                count += 1
    print(count, "flag computations, leading coefficients and strict sequences checked.")
    for r in range(1,21):
        for c,b,v in product(range(-3,4),repeat=3):
            # A_r(D-cz,H)=0 means Q_r(D,H) = c*b, where b=a_(r-1).
            derivative = (r+1)*v-2*c*r*(c*b)+c*c*(r-1)*b
            assert derivative==(r+1)*(v-2*c*(c*b)+c*c*b)
    print(20*7**3,"derivative identities checked, including the first transition.")
    # A two-variable cancellation in Q[i]. The parameter -1/(1+i/3)^10
    # lies strictly within the range of F(a,b)=(a+b)-(a-b)i/2.
    mul = lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    x=(F(1),F(0))
    for _ in range(10):
        x=mul(x,(F(1),F(1,3)))
    norm=x[0]**2+x[1]**2
    g=(-x[0]/norm,x[1]/norm)
    assert g[0]>2*abs(g[1]) and mul(g,x)==(-1,0)
    print("Cyclic cancellation in the stated rational cone checked exactly.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
