"""Finite exact arithmetic controls for the additional Turan arguments."""
from fractions import Fraction as F
from itertools import product
def choose(x):return x*(x-1)//2
def f(m):return (5*m*m-m)//2
total=0
for l in range(1,51):
    for a,t in product(range(l+1),repeat=2):
        edges=l*l+a*t+(l-t)*l+2*choose(l)-choose(a)-choose(l-t)
        assert edges==f(l)-choose(a-t)
        if abs(a-t)<=1:assert f(l)-1<=edges<=f(l)
        total+=1
print(total,'induced template sizes passed')
total=0
for m in range(2,36):
    for a in range(1,m):
        for l in range(1,m+1):
            rho=F(l,m)
            x=rho*a
            i=int(x)
            law=[(i,1-(x-i)),(i+1,x-i)]
            assert sum(p*j for j,p in law)==x
            assert all(max(0,l-m+a)<=r<=min(l,a) for r,p in law if p>0)
            var=(x-i)*(1-(x-i))
            assert sum(p*r*(l-r) for r,p in law)==rho*rho*a*(m-a)-var
            assert sum(p*r*(r-1) for r,p in law)==x*x-x+var
            if a>=2:assert x*x-x+var<=rho*rho*a*(a-1)
            total+=1
print(total,'rounding controls passed')
total=0
for sizes in product(range(7),repeat=3):
    for k in range(2,12):
        def incr(s,k):
            s=list(s)
            for _ in range(k):s[s.index(min(s))]+=1
            return sum(map(choose,s))
        optimum=min(choose(sizes[0]+x)+choose(sizes[1]+y)+choose(sizes[2]+k-x-y)
                    for x in range(k+1) for y in range(k+1-x))
        for m in (1,2,5):
            assert incr(sizes*m,m*k)==m*optimum
            total+=1
print(total,'imbalanced allocation controls passed')
