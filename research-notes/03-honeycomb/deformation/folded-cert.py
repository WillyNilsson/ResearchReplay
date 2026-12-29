
"""Exact local checks for folded.md. Requires SymPy."""
from functools import lru_cache
from sympy.polys.domains import QQ
from itertools import product
K=QQ.cyclotomic_field(16)
Q=K.unit
q,I,d=Q**2,Q**4,Q**2+Q**-2
mu=Q**3+Q**-3
rho=(Q+Q**-1)**-1
# A Laurent polynomial in two variables, filtering zero terms.
class R(dict):
    def __init__(self,a=0):
        if type(a)==dict or isinstance(a,R):
            super().__init__((k,x) for k,x in a.items() if x)
        elif a:
            super().__init__({(0,0): K.convert(a)})
        else: super().__init__()
    def __neg__(self):return R({k:-x for k,x in self.items()})
    def __add__(self,v):
        b=dict(self)
        for k,x in R(v).items():b[k]=b.get(k,0)+x
        return R(b)
    __radd__=__add__
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        b={}
        for (i,j),x in self.items():
            for (p,l),y in R(v).items():
                k=i+p,j+l
                b[k]=b.get(k,0)+x*y
        return R(b)
    __rmul__=__mul__
    def __pow__(self,p):
        assert len(self)==1
        (i,j),x=next(iter(self.items()))
        return R({(p*i,p*j):x**p})
A=R({(1,0):K.one});B=R({(0,1):K.one})
def s(z):return (z-z**-1)*(-I/2)
def c(z):return (z+z**-1)/2 if not isinstance(z,R) else (z+z**-1)*K.convert(QQ(1,2))
def p(z,j):return 2*s(z*Q**(-j))


# All bra expressions are cleared at common denominators.
def omt():
    return {(1,-1):q,(-1,1):q**-1}
def add(d,k,x):
    if x:d[k]=d.get(k,0)+x
def same(a,b):
    assert not any(a.get(k,0)-b.get(k,0) for k in set(a)|set(b))
def scale(a,t):
    return {k:x*t for k,x in a.items()}
def kron(a,b):
    return {i+j:x*y for i,x in a.items() for j,y in b.items() if x and y}
def kp(z,e):
    if e:return {(e,0):s(Q**3*z**-2),(0,e):s(Q**3*z**-2)}
    v=scale(omt(),s(z));v[0,0]=kd(z)
    return v
def kd(z):return s(z**-1*Q**3)
def pp(a,b,e):
    v=kron(kp(a,e),kp(b,0))
    if e:
        for k,x in kron(kp(a,0),kp(b,e)).items():add(v,k,x)
    return v
def braid(v,j,z):
    a=s(z*Q**2)*s(z*Q**3)
    b=s(z**-1*Q**3);w=s(z)
    u,t,h=s(Q**2)*b,w*b,s(Q**2)*w
    k,f=s(z**-1*Q**2)*b,-w*s(z**-1*Q)
    g=omt();ans={}
    for key,x in v.items():
        i,l=key[j:j+2]
        def A(i,l,r):add(ans,key[:j]+(i,l)+key[j+2:],x*r)
        if i*l==1:A(i,l,k)
        elif i*l==-1:
            A(i,l,k);A(0,0,h*g[i,l])
            for (p,r),c0 in g.items():A(p,r,f*(g[i,l]*c0))
        elif i or l:A(i,l,u);A(l,i,t)
        else:
            A(0,0,a)
            for (p,r),c0 in g.items():A(p,r,h*c0)
    return ans,a


def spin():
    cup=omt();cup[0,0]=1
    T={0:scale(omt(),rho)}
    T[0][0,0]=1
    for j in [-1,1]:T[j]={(0,j):rho,(j,0):rho}
    for e in [0,1,-1]:
        v,a=braid(kp(A,e),0,A**-2)
        same(scale(v,kd(A**-1)),scale(kp(A**-1,e),a*kd(A)))
        v=pp(B,A,e);c0=R(1)
        for j,z in [(1,A*B),(0,A*B**-1),(2,B*A**-1),(1,A**-1*B**-1)]:
            v,a=braid(v,j,z);c0=c0*a
        same(v,scale(pp(A,B,e),c0))
        b=A**-1*Q**3
        v={}
        for (i,j,k,l),x in pp(A,b,e).items():
            add(v,(i,l),x*cup.get((j,k),0))
        same(v,{} if e else scale(cup,kd(A)*kd(b)))
        b=A**-1*Q**2;h=A**-1*Q
        v={}
        for (i,j,k,l),x in pp(A,b,e).items():
            for n in T:add(v,(i,n,l),x*T[n].get((j,k),0))
        v,a=braid(v,1,h**-1*b**-1)
        r={}
        for (n,l),x in kp(h**-1,e).items():
            for (i,j),y in T[n].items():add(r,(i,j,l),x*y)
        same(scale(v,kd(h**-1)),scale(r,a*kd(A)*kd(b)))
    print("spin checks passed",flush=True)
if __name__=="__main__":spin()


# All relevant one-angle rational identities.
U=K.frac_field("Z")
Z=U.gens[0]
L=(-1,0,1)
def f(h,x):
    if h==0:return x**2+x**-2-f(1,x)-f(-1,x)
    if h>0:x=x**-1
    return mu*s(x*Q**-1)*s(x**2*Q**5)/(c(x)*s(x**2*Q))
def entry(t,a,b):
    if a>b:
        sign,num,den=entry(t,b,a)
        def flip(P):
            return tuple(0 if k==0 else 8-k for k in P)
        return sign*(-1)**(num.count(0)+den.count(0)),flip(num),flip(den)
    if a==b==1:return entry(t,-1,-1)
    if a==0 and b==1:return entry(t,-1,0)
    if not t:
        if a==b==0:return 1,(2,3,5,6),(1,7)
        if b==-1:return 1,(2,3,5,6),()
        if b==0:return -1,(3,5,6),(0,)
        return 1,(5,6),(0,1)
    if a==b:return 1,((4,4) if not a else ()),()
    if b==0:return 1,(5,5),()
    return 1,(5,5,6,6),()
def g(t,a,b,x):
    sign,num,den=entry(t,a,b)
    y=x**0*sign
    for j in num:y=y*p(x,j)
    for j in den:y=y/p(x,j)
    return y
def J(t,a,b,x,y):
    return g(t,a,b,y/x)*g(t,a,-b,1/(x*y))
def ar(h):return 2*d if not h else 1+d-I*h
def W(h,x):return ar(h)*x**2+ar(-h)*x**-2


def gas():
    x=Z
    assert p(Q,2)*p(Q,3)*p(Q,0)/p(Q,7)==-mu**2
    assert not ((f(-1,x)*f(1,x*Q)*g(0,-1,-1,x**-2/Q))-(mu**2*f(0,x)*f(0,x*Q)*g(0,0,0,x**-2/Q)))
    assert not ((f(-1,x)*f(1,x*Q**3))-(mu**2))
    pairs=[(-1,0),(-1,1),(0,1)]
    for h,k in pairs:
        assert not ((f(h,x)*f(k,x*Q**2)*J(0,h,k,x,x*Q**2))-(-2*p(x**-2,5)*p(x**-2,7)*p(x**2*Q**3,5)*f(h+k,x*Q)))
    for t,a in product([0,1],L):
        u=lambda h,j:g(t,h,a,x*Q**-j)
        assert not ((u(0,0)*u(0,1))-(u(-1,0)*u(1,1)))
        assert not ((u(-1,0)*u(1,3))-(p(x,5)**2*p(x,6)**2))
        for h,k in pairs:
            assert not ((u(h,0)*u(k,2))-(p(x,5)**2*u(h+k,1)))
    y=Q**3/x
    val=0
    for a,h in product(L,L):
        val+=f(a,x)*f(h,y)*(J(0,a,h,x,y)-J(1,a,h,x,y))*(W(a,x)+W(h,y))
    ell=lambda x:s(x**-2*Q**3)/s(x**-1*Q**3)
    assert not ((val*c(Q)/d)-(2*ell(x)*ell(y)*mu**2*p(x**2,5)*p(x**2,6)*p(x/y,5)*p(x/y,6)))
    print("gas checks passed",flush=True)
if __name__=="__main__":gas()


def F(h):return mu*Q**h if h else K.one
def delta(h):return -(1+q**(-h)) if h else -d
def gamma(h):return (1+d-h*I)/2 if h else K.one
def beta(t,h):
    if not h:return K.convert(-2*t)
    return ((2+d)*(-1+I*h)) if t else -1+I*h*(1+d)
def asym(t,a,h):
    sign,num,den=entry(t,a,h)
    n=len(num)-len(den)
    assert n==2+2*(-1)**t*a*h
    lead=sign*(-I)**n*Q**(sum(den)-sum(num))
    sub=sum(q**j for j in den)-sum(q**j for j in num)
    return lead,K.convert(sub)
def coeffs():
    def fm(z):
        return mu*Q**-1*(z-q)/(z+1)*(z**2-q**-5)/(z**2-q**-1)
    assert not (fm(Z**2)-f(-1,Z))
    assert F(-1)+F(1)==d
    for z in [Q**-3,-Q**-3]:
        assert fm(z)==z+z**-1 and not fm(z**-1)
    for t,h,a in product((0,1),L,L):
        x,u=asym(t,a,h);y,v=asym(t,-h,a)
        assert x*y==Q**((4+2*a*a)*(-1)**t*h)
        assert u==d**t*gamma(h)*ar(a)+beta(t,h)
        assert v==d**t*gamma(h)*ar(-a)+beta(t,h)
    print("first-order coefficients passed",flush=True)


def proj(x):
    # real part via field conjugation, ANP coefficients high degree first
    y=K.zero
    for v in x.to_list():
        y=y*Q**-1+K.convert(v)
    return (x+y)/2
def cross():
    xi=q**-3
    for j,wanted in enumerate([-24+16*d,4-4*d,32-20*d,32-20*d,6-3*d,6-3*d]):
        D,D1,UX,UY,X,Y=(K.convert(int(i==j)) for i in range(6))
        def lh(h,t):
            return gamma(h)*(d**t*X+d**(1-t)*Y)+beta(t,h)*UX+beta(1-t,h)*UY
        a=D1-delta(0)*D-lh(0,0);b=D1-delta(0)*D-lh(0,1)
        R0={h:(Q**h*a-Q**(-h)*b)/(mu*(q-q**-1)*h) for h in [-1,1]}
        val=K.zero
        for h,k in product(L,L):
            factor=F(h)*F(k)*g(1,h,k,Q**-3)*asym(1,-k,h)[0]*xi**(h*k-k*k)
            a=ar(h)+xi*ar(k)
            if h==k:
                assert factor==(-I*h*mu**2 if h else 2+xi+xi**-1)
                val+=factor*(X+Y+a*(lh(h,0)+lh(h,1)/xi+(1+xi**-1)*delta(h)*D))
            if abs(h-k)==1:val+=factor*a*R0[h-k]
        assert proj(val)==wanted
    print("cross-fusion coefficients passed")
if __name__=="__main__":
    coeffs();cross()
