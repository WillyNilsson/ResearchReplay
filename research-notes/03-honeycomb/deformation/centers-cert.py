"""Exact two-center checks, in the univariate rational field QQ(zeta16)(E)."""
from runpy import run_path
from pathlib import Path
globals().update(run_path(str(Path(__file__).with_name("folded-cert.py"))))
def g1(h,k,E):
    if h==k:js=(4,) if h==0 else ()
    elif h<k:js=(5,) if k-h==1 else (5,6)
    else:js=(3,) if h-k==1 else (3,2)
    res=1
    for j in js:res*=p(Q**-3,j)*p(Q**-3*E**2,j)
    return res
def test(E):
    w=q**3/E**4;g=Q**3/E**2;xi=q**-3*E**2;c=(E**2+E**-2)/2
    chi=2*c+xi+1/xi
    B=(1-q**3*w-E**-2*(w-q**-3))/(1+w)
    for j in range(6):
        D,UX,UY,X,Y,Jc=[U.convert(int(j==i))for i in range(6)]
        SX=X;SY=Y;S=U.convert(int(j==5))
        J=(X+E**2*Y-2*mu*E*S)/2
        Jc=(X+E**-2*Y-2*mu/E*S)/2
        X=2*(1+d)*UX-X;Y=2*(1+d)*UY-Y

        D1X=2*(1+d)*(UX+c*UY)-d*(J+Jc)
        D1Y=2*(1+d)*(UY+c*UX)-d*(J/E**2+Jc*E**2)
        def lh(h,t):
            return ((d*c)**t*gamma(h)*X+(d*c)**(1-t)*gamma(h)*Y+beta(t,h)*c**t*UX+beta(1-t,h)*c**(1-t)*UY)
        a=D1X-delta(0)*D-lh(0,0);b=D1Y-delta(0)*D-lh(0,1)
        R0={h:(Q**h*a-Q**(-h)*b)/(mu*(q-q**-1)*h) for h in [-1,1]}
        T=0;K=0;D1=0
        for h,k in product(L,L):
            factor=F(h)*F(k)*g1(h,k,E)*Q**(-(2+h*k)*(h+k))*xi**(h*k-k*k)
            a=2*(1+d)*(1+E**2*xi)-ar(h)-E**2*xi*ar(k)
            if h==k:
                assert not (factor-(-I*h*mu**2 if h else chi))
                T+=factor*a*D
                x=factor*(lh(h,0)+lh(h,1)/xi+(1+xi**-1)*delta(h)*D)
                K+=a*x
                D1+=x
            elif abs(h-k)==1:
                x=factor*R0[h-k]
                K+=a*x
                D1+=x
        if not j:T0=T
        k0=1+d*w+w**2
        JL=k0/w/(1+w);Jconst=(1-d*mu**2*k0/(1+w)**2)*J
        SL=(T/chi-2*JL*D)/(2*mu*E)
        Sc=(SX+E**2*SY+K/chi-T0*D1/chi**2-2*Jconst)/(2*mu*E)

        CL=E/Q**3*(1+mu*g/(1+w))
        Cc=CL*(q**3+E**-2)*D+E/Q**3*mu*g/(1+w)*d*J*I*(w-q**-3)*(w-q**-2)/(1-q**-5)/(1+w)
        assert not (SL-D*CL)
        assert not (Sc-Cc-S-B*(mu*E*(SY-SX)/2+(q-1-E**2*(q**-1-1))*S))
        print("checked",j,flush=True)
test(Z)
