"""Lamé count in degrees 2 to 31. Run alongside check_low.py.
mpmath proposes root centers. Only integer inequalities certify them.
"""
from fractions import Fraction as Q
from itertools import product
import mpmath as mp
import check_low as low
from check_low import Ball

low.B = 2304
D = low.D = 1 << low.B


def forms(n):
    w=Q(163,200*n*(n+1))
    # E2, E4, E6 at q=i*w. Terms after m have size at most
    # 504 (m+1)^6 w^(2m+2) times a geometric factor < 2.
    t=Ball.real(-w*w)
    power=Ball.real(1)
    E=[Ball.real(1) for _ in range(3)]
    m=430
    assert 1008*(m+1)**6*w**(2*m+2)<Q(1,D)
    for k in range(1,m+1):
        power=power*t
        for i,s in enumerate((-24,240,-504)):
            a=sum(d**(2*i+1) for d in range(1,k+1) if k%d==0)
            E[i]=E[i]+power*(a*s)
    eta,g,h=[u.widen(1) for u in E]
    return eta,12*g,8*h,w


def logsmall(v):
    assert 1<=v<=2
    z=Ball.real((v-1)/(v+1))
    a=Ball(0)
    for k in range(129,-1,-1):
        a=a*z*z+Ball(2*D)/(2*k+1)
    return (a*z).widen(1+(D//(3**258)))


def logY(w):
    k=0
    while w<Q(1,2):
        k+=1
        w*=2
    return logsmall(1/w)+k*logsmall(Q(2))


def predict(n,g,h):
    mp.mp.dps=320
    a,b,c=mp.polyroots([4,0,-mp.mpf(g.a)/D,-mp.mpf(h.a)/D],
                       maxsteps=1000,extraprec=80)
    a,b,c=sorted([a,b,c],key=lambda t:abs(3*t*t-mp.mpf(g.a)/(4*D)))
    d=(a-b)*(a-c)
    N=n*(n+1)
    for t in product((0,1),repeat=3):
        s=sum(t)
        if (n-s)%2 or n<s:
            continue
        p=[1]
        prev=[]
        for k in range((n-s)//2+1):
            diag=(12*a*k*k+4*k*(3*a*t[0]+(a-c)*t[1]+(a-b)*t[2])
                  +(s*(s+1)-N)*a+(2*s-1)*(a*t[0]+b*t[1]+c*t[2]))
            off=((2*k-2+s)*(2*k-1+s)-N)*(2*k*(2*k-1+2*t[0])*d)
            prev,p=p,[u-v*diag-w*off for u,v,w in
                      zip(p+[0],[0]+p,[0,0]+prev)]
        for r in mp.polyroots(p,maxsteps=2500,extraprec=130):
            yield Ball(int(mp.re(r)*D),int(mp.im(r)*D))


def spectral(n,g,h,z):
    a=[Ball(D*int(i==n)) for i in range(n+3)]
    d=[Ball(0) for _ in a]
    for k in range(n-1,-1,-1):
        den=2*(2*k+1)*(k*(k+1)-n*(n+1))
        def step(p,v):
            first=4*(z*p[k+1]+v)
            second=(g*p[k+2]*(2*k+3)/2+(k+3)*h*p[k+3])*(k+2)
            return (first+second)*(k+1)/den
        a[k]=step(a,0)
        d[k]=step(d,a[k+1])
    b,c,e=a[:3]
    f,r,u=d[:3]
    W=-h*c*c+4*h*b*e+g*b*c+4*z*b*b
    W1=-2*h*c*r+4*h*(f*e+b*u)+g*(f*c+b*r)+4*b*b+8*z*b*f
    return W,W1,a


def sign(n,eta,g,h,y,a):
    moments=[]
    for i in [0,1]:
        m=[Ball.real(1-i),Ball.real(i)]
        for k in range(n-1):
            m.append(((2*k+1)*g*m[k]+2*k*h*m[k-1])/(8*k+12))
        moments.append(sum(u*v for u,v in zip(m,a)))
    c,u=moments
    slope=y+6*u/(c-eta*u)
    assert abs(slope.a)>slope.e+D//200
    return int(slope.a<0)


def verify(n):
    eta,g,h,w=forms(n)
    y=logY(w)
    r=D//10**228
    centers=list(predict(n,g,h))
    assert len(centers)==2*n+1
    negatives=0
    for i,z in enumerate(centers):
        assert all(max(abs(z.a-v.a),abs(z.b-v.b))>2*r for v in centers[:i])
        W,_,_=spectral(n,g,h,z)
        _,G,a=spectral(n,g,h,z.widen(r))
        assert W.norm()*D < (max(abs(G.a),abs(G.b))-G.e)*r
        negatives+=sign(n,eta,g,h,y,a)
    assert negatives==n//2-1
    print("degree",n,"roots",len(centers),"negative",negatives,
          "unitary",n-negatives,flush=True)


if __name__=="__main__":
    for n in range(2,32):
        verify(n)

