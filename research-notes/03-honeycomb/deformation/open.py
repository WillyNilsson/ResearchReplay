import sympy as s
import numpy as np
x=s.symbols('x')
c=lambda n:(x**(int(2*n))+x**(-int(2*n)))/2
y=lambda n:(x**(-int(2*n))-x**(int(2*n)))/2
M=[s.cancel((c(4)-c(3)+c(2)+z*(1-2*c(1)))/y(4)) for z in [1,-1]]
def terms(v):
 r=s.cancel(v*(1-x**48))
 assert r.as_numer_denom()[1].free_symbols==set(),r
 return {i:r.coeff(x,i) for i in range(-1,49) if r.coeff(x,i)!=0}
def small(v,N=20):
 a,b=[s.Poly(t,x) for t in s.cancel(v).as_numer_denom()]
 coeff=[]
 for i in range(N):
  coeff.append((a.nth(i)-sum(b.nth(k)*coeff[i-k] for k in range(1,i+1)))/b.nth(0))
 return [(i/2,v) for i,v in enumerate(coeff) if v]
Mpp=1/M[0];Mpm=1/M[1];j0=y(2)/y(4)-y(.5)/y(2); jD=y(3)/y(4);kD=(c(3)+1)/y(4);jE=y(1)/y(4);g=y(1)/c(1.5)
print('M0prime,M1prime')
for w in (1,-1): print(small((Mpp+w*Mpm)/2))
for Q in [0,1]:
 for q in ([-1,1] if Q else [0]):print('source Q,q',Q,q,small(-(j0+Q*jD)*Mpp+q*kD*Mpm))
print('endpoint',small(jE*Mpp))
M0,M1=[(M[0]+w*M[1])/2 for w in [1,-1]]

for v in [g*g*M0,g*g*M1,g*j0,g*jD,g*kD]: print(terms(v))
from math import *
l=pi/8
def logsin(t):
 return log(abs(sin(pi*t/48)))
def I(v):
 u=list(terms(v).items())
 return lambda t:sum(c*(logsin(i+2*t)+logsin(i-2*t)) for i,c in u)/4
f,h,e=I(g*g*M0),I(g*g*M1),I(g*j0)
def P0(t):
 s=lambda j: 4*sin(l*(j+t))*sin(l*(j-t))
 return exp(2*f(t)) * s(2)*s(3)/s(1)
def P1(t):
 return exp(2*h(t))*cos(l*t)**2
def D(t):
 return exp(f(0)+h(2*t)-2*e(t))
for t in (0,.25,.5,.75,.99,1.49):
 print(t,P0(t),P1(t), P0(t)/P1(t),D(t))
from collections import Counter
def w(t): # 2 sin((s+t) lambda)
 return Counter({(2*t+16*i)%48:1 for i in range(3)})
def cadd(*xs):
 v=Counter()
 for a,u in xs:
  for i,q in u.items():v[i]+=a*q
 return {i:v[i] for i in sorted(v) if v[i]}
g0=cadd(*[(1,w(j)) for j in [2,-2,3,-3]],(-1,w(1)),(-1,w(-1)))
g1=cadd((2,w(4)))
tan={i:1 if i%12==0 else -1 for i in range(0,48,6)}
bb=cadd((2,w(3)),(2,w(-3)),(2,tan),(-2,w(0)))
for u,v in [(g0,M0),(g1,M1)]:
 assert cadd((1,bb),(-1,u))==terms(g*g*v)
assert s.cancel(g*(jD+kD)-2*(x**3-x**7)/(1-x**16))==0
assert s.cancel(g*(jD-kD)-2*(-x**9+x**13)/(1-x**16))==0
print("exact powers OK")
