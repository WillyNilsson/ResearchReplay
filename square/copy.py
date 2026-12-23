"""Coefficient extraction for the common label, and the quotient recurrence."""
from itertools import product
for C in range(1,21):
    selected=set()
    for h,u,w,g in product(range(C),repeat=4):
        if C-1-h+u+C-1-w+g!=2*C-2:continue
        loss=(-h*h+2*h*u)-2*h*w+g*g
        assert loss==(g-h)**2
        if loss==0:selected.add((h,u,w,g))
    assert selected=={(h,u,u,h) for h,u in product(range(C),repeat=2)}
for q in range(2,30):
    r,s=1,q
    for m in range(1,100):
        assert s*s-r*(q*s-r)==1 and s>r
        if q==2:assert s==m+1
        r,s=s,q*s-r
print('Common labels through 20 and 2772 recurrence steps passed')

# Recover the selected coefficient on a monomial basis, without rounding.
from fractions import Fraction

def weight(nodes, j, degree):
    coeff = [Fraction(1)]
    for i in nodes:
        if i == j:
            continue
        out = [Fraction(0)] * (len(coeff) + 1)
        for k, a in enumerate(coeff):
            out[k] -= i * a / (j - i)
            out[k+1] += a / (j - i)
        coeff = out
    return coeff[degree]

for C in range(1, 10):
    nodes = range(4*C-3)
    degree = 2*C-2
    w = [weight(nodes, j, degree) for j in nodes]
    for k in nodes:
        assert sum(w[j]*j**k for j in nodes) == int(k == degree)
print("Exact Lagrange coefficient extraction passed for label sizes 1 through 9")
