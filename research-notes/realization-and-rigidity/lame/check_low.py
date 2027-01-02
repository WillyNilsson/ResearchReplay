"""Interval certificate for three integrals in the Lamé count.

Python 3 standard library. Floating point is used only for suggesting a root
and choosing a grid. Every bound, including the grid's nodal polynomial, is
checked with integers.
"""
from fractions import Fraction as Q
import math
from functools import lru_cache

T = Q(33, 10)
B = 196
D = 1 << B

# A Gaussian dyadic center and Euclidean radius, all multiplied by D.
class Ball:
    __slots__ = ("a", "b", "e")

    def __init__(self, a, b=0, e=0):
        self.a, self.b, self.e = a, b, e

    @staticmethod
    def real(r):
        if type(r) is int:
            return Ball(r*D)
        return Ball((r.numerator*D)//r.denominator, 0, 1)

    def center(self):
        return Ball(self.a, self.b)

    def widen(self, e):
        return Ball(self.a, self.b, self.e+e)

    def norm(self):
        return abs(self.a)+abs(self.b)+self.e

    def __add__(u, v):
        if type(v) is int:
            return Ball(u.a+D*v, u.b, u.e)
        return Ball(u.a+v.a, u.b+v.b, u.e+v.e)

    __radd__ = __add__

    def __neg__(u):
        return Ball(-u.a, -u.b, u.e)

    def __sub__(u, v):
        return u + (-v)

    def __rsub__(u, v):
        return v + (-u)

    def __mul__(u, v):
        if type(v) is int:
            return Ball(u.a*v, u.b*v, u.e*abs(v))
        a,b = u.a, u.b
        c,d = v.a, v.b
        e = (u.e*(abs(c)+abs(d)+v.e) + v.e*(abs(a)+abs(b))) >> B
        return Ball((a*c-b*d)>>B, (a*d+b*c)>>B, e+3)

    __rmul__ = __mul__

    def inv(u):
        a,b,e = u.a, u.b, u.e
        m = max(abs(a),abs(b))
        assert m>e
        den = a*a+b*b
        return Ball((a<<(2*B))//den, (-b<<(2*B))//den,
                    (e<<(2*B))//(m*(m-e))+3)

    def __truediv__(u, v):
        if type(v) is int:
            return Ball(u.a//v, u.b//v, u.e//abs(v)+3)
        return u*v.inv()

    def real_interval(u):
        return Q(u.a-u.e,D), Q(u.a+u.e,D)


# A real 2-jet in s, l1 radius for the three coefficients.
def jet(a,b=0,c=0):
    return int(a*D),int(b*D),int(c*D),3


def add(u,v):
    return u[0]+v[0],u[1]+v[1],u[2]+v[2],u[3]+v[3]


def sub(u,v):
    return u[0]-v[0],u[1]-v[1],u[2]-v[2],u[3]+v[3]


def mul(u,v):
    a,b,c,e = u
    h,i,j,f = v
    r = ((abs(a)+abs(b)+abs(c))*f + (abs(h)+abs(i)+abs(j)+f)*e)>>B
    return (a*h)>>B, (a*i+b*h)>>B, (a*j+b*i+c*h)>>B, r+4


def flip(u):
    return u[0],-u[1],u[2],u[3]


def even_group(x, order=136, T=T):
    """Trace on the graph of the perturbed subspace of modes -2, 0, 2."""
    @lru_cache(None)
    def v(r,k):
        assert abs(r-k)==2
        l=(r+k)//2
        return jet(T*(x*k*l-1),T*x*(k+l),T*x)

    @lru_cache(None)
    def div(r,a):
        return jet(Q(1,a*a-r*r), Q(-2,(a*a-r*r)*(a+r)),
                   Q(4,(a*a-r*r)*(a+r)**2))

    # H_BA + H_BB X = X(H_AA + H_AB X).
    @lru_cache(None)
    def X(n,r,a):
        if r<0:
            return flip(X(n,-r,-a))
        m=(r-a)//2
        if n<m or (n-m)%2:
            return (0,0,0,0)
        if n==1:
            return mul(div(r,a),v(r,a))
        g=(0,0,0,0)
        for k in (r-2, r+2):
            if k>=4:
                g=add(g,mul(v(r,k),X(n-1,k,a)))
        for c in (a-2,a+2):
            if abs(c)<=2:
                g=sub(g,mul(X(n-1,r,c),v(c,a)))
        for c in (-2,2):
            k=2*c
            z=(0,0,0,0)
            for i in range((r-c)//2,n-abs((k-a)//2),2):
                z=add(z,mul(X(i,r,c),X(n-1-i,k,a)))
            g=sub(g,mul(v(c,k),z))
        return mul(g,div(r,a))

    u=Ball.real(-4*T*T*x*x)
    prev=Ball.real(3)
    result=Ball.real(0)
    for m in range(2,order+1,2):
        a,b,c,e=mul(v(2,4),X(m-1,4,2))
        prev=prev*u+Ball(c,0,e)*(2*(-1)**(m//2))
        result=result-prev/m
    X.cache_clear()
    return result

def ujet(r,x):
    a=1-x*(r*(r+1))
    b=-x*(2*r+1)
    c=1-x*((r+1)*(r+2))
    d=-x*(2*r+3)
    return a*c, b*c+a*d, b*d-x*(a+c)


def table(j,x):
    return [(r,*ujet(r,x)) for r in range(j+30,j-1,-2)]


def proposal(j,t,x,rows,T2,p):
    # Floating point predictor, then two corrections. Only the subsequent
    # ball inclusion is used, so even a faulty predictor is harmless.
    t,x=float(t),float(x)
    w=1j*t if j==1 else 0
    z=j*j+w
    for _ in range(7):
        a,b=(j+32)**2-z,-1
        for r in range(j+30,j-1,-2):
            u=(1-x*r*(r+1))*(1-x*(r+1)*(r+2))
            v=t*t*u/a
            a,b=r*r-z+v,-1-v*b/a
        z-=(a+w)/b
    z=Ball(round(z.real*D),round(z.imag*D))
    for _ in range(2):
        a,b=(j+32)**2-z,Ball(-D)
        for r,u,_,_ in rows:
            v=T2*u/a
            a,b=r*r-z+v,-1-v*b/a
        z=(z-(a+p)/b).center()
    tail=D//10**30+1
    a=(j+32)**2-z
    for r,u,_,_ in rows:
        a=r*r-z+T2*u/a
    bound=27 if j==1 else 17
    assert (z-p-j*j).a**2+(z-p-j*j).b**2 < (bound*D//10-100)**2
    assert (a+p).norm()+tail < D//10**28
    return z.widen(D//10**27+1)


def integrand(j,t,x,X,rows):
    y=Ball.real(t)
    tt=y*y
    p=Ball(0,y.a,y.e) if j==1 else Ball(0)
    z=proposal(j,t,x,rows,tt,p)
    f,g,h,k=(j+32)**2-z, Ball(2*(j+32)*D),Ball(D),Ball(-D)
    for r,u,v,w in rows:
        a=f.inv()
        b=-g*a*a
        c=-a*(g*b+h*a)
        f=r*r-z+tt*u*a
        g=2*r+tt*(v*a+u*b)
        h=1+tt*(w*a+v*b+u*c)
        k=-1-tt*u*a*a*k
    tail=D//10**30+1
    g,h,k=(q.widen(tail) for q in (g,h,k))
    if j==1:
        _,_,w=ujet(-1,X)
        beta=(-2*p*h-g*g+tt*w)/(2*p*k)
        # Re selects the average over the two conjugate roots.
        beta=Ball(beta.a,0,beta.e)
        lead=Ball(0)
    else:
        u,v,_=ujet(0,X)
        beta=(z*g*g+2*tt*(u*h-v*g))/(-2*tt*u*k)
        lead=Ball(32*D)/(tt*u)
    return (1+lead-beta/(1+4*tt*X*X))/y


def factor(poly,a):
    out=[Q(0)]*(len(poly)+1)
    for i,c in enumerate(poly):
        out[i+1]+=c
        out[i]-=c*a
    return out


def cheb(poly):
    # Substitute z = (Y+1/Y)/2.
    d=len(poly)-1
    ans=[Q(0)]*(2*d+1)
    for i,c in enumerate(poly):
        for j in range(i+1):
            ans[d+2*j-i]+=c*math.comb(i,j)/(2**i)
    return ans


def grid(n):
    nodes=[Q(round(10**8*math.cos(math.pi*(i+0.5)/n)),10**8)
           for i in range(n)]
    poly=[Q(1)]
    for z in nodes:
        assert abs(z)<1
        poly=factor(poly,z)
    assert sum(map(abs,cheb(poly)))<=Q(3,2**n)
    basis=[]
    for a in nodes:
        f=[Q(1)]
        scale=Q(1)
        for b in nodes:
            if a!=b:
                f=factor(f,b)
                scale*=a-b
        assert len(f)==n
        basis.append([c/scale for c in f])
    return nodes,basis


def quadrature(scale):
    nodes,basis=grid(32)
    weights=[sum(c/(j+1) for j,c in enumerate(f) if j%2==0)
             for f in basis]
    assert sum(weights)==1 and min(weights)>0
    return [(scale*(2*i+1+z)/30,Ball.real(scale*w/15))
            for i in range(15) for z,w in zip(nodes,weights)]


def endpoint(x):
    z=Q(163,200)
    u=-(x*z)**2
    # (sum (2k+1) u^k/(1-u^(2k+1))) / (1 + 24 sum k u^k/(1+u^k)).
    a=[sum(24*k*(-1)**(m//k-1) for k in range(1,m+1) if m%k==0)
       for m in range(9)]
    d=[]
    for m in range(9):
        c=sum(2*k+1 for k in range(m+1) if (m-k)%(2*k+1)==0)
        d.append(c-sum(a[j]*d[m-j] for j in range(1,m+1)))
    raw=4*z*sum(c*u**j for j,c in enumerate(d))
    v=Q(int(raw*10**32),10**32)
    assert Q(32599,10000)<v<Q(32601,10000)
    return v


def value(j,x,rule):
    if j==0:
        return even_group(x,T=endpoint(x))
    X=Ball.real(x)
    rows=table(j,X)
    ans=Ball(0)
    for t,w in rule:
        ans=ans+w*integrand(j,t,x,X,rows)
    return ans


def check_low():
    order=14
    nodes,basis=grid(order)
    weights=[[Ball.real(c) for c in cheb(f)] for f in basis]
    rules={z:quadrature(endpoint((1+z)/2000)) for z in nodes}
    # Analytic constants proved in the text, cross-checked here.
    rho=T/Q(39,10)
    assert 86000*rho**138/(138*(1-rho*rho)) < Q(1,10**6)
    assert 3*T*10**10*(Q(11,40)**32) < Q(1,10**6)
    xerr=3*T*10**10*(Q(1,16)**order)
    bounds=[(-95,-93),(-19,-17),(-138,-136)]
    for j in (0,1,2):
        Laurent=[Ball(0) for _ in range(2*order-1)]
        for z,w in zip(nodes,weights):
            u=value(j,(1+z)/2000,rules[z])
            u=u.widen(D//10**6+1)
            Laurent=[a+b*u for a,b in zip(Laurent,w)]
        m=order-1
        L,H=Laurent[m].real_interval()
        r=xerr+sum(Q(a.norm(),D) for a in Laurent[:m]+Laurent[m+1:])
        L,H=L-r,H+r
        l,h=bounds[j]
        assert Q(l,1000)<L and H<Q(h,1000)
        print(("even sum","odd average","sine")[j], "correction in",
              L*10**6//1,-(-H*10**6//1),"millionths",flush=True)


if __name__=="__main__":
    check_low()
