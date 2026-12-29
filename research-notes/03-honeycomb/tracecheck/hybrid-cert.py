
"""Exact checks for hybrid.md. Keep ../deformation/folded-cert.py adjacent."""
from pathlib import Path
from runpy import run_path
globals().update({k:v for k,v in run_path(str(Path(__file__).resolve().parents[1]/'deformation'/'folded-cert.py')).items() if not k.startswith('_')})
def m2(z):
    k=s(z);D=kd(z)-k*(z**2+z**-2)*mu**-1
    v=scale(kp(z,0),z**2+z**-2)
    add(v,(0,0),k*(-mu))
    add(v,(1,-1),D*(-mu/q))
    for j,w in omt().items():add(v,j,s(z**2*Q**-1)*k*(-mu*d*w))
    return v
def p2(a,b):
    v=kron(m2(a),kp(b,0))
    for k,x in kron(kp(a,0),m2(b)).items():add(v,k,x)
    for k,x in kron(kp(a,1),kp(b,-1)).items():add(v,k,x*(-mu/q))
    return v
def spin2():
    cup=omt();cup[0,0]=1
    T={0:scale(omt(),rho)}
    T[0][0,0]=1
    for j in [-1,1]:T[j]={(0,j):rho,(j,0):rho}
    v,a=braid(m2(A),0,A**-2)
    same(scale(v,kd(A**-1)),scale(m2(A**-1),a*kd(A)))
    v=p2(B,A);c0=R(1)
    for j,z in [(1,A*B),(0,A*B**-1),(2,B*A**-1),(1,A**-1*B**-1)]:
        v,a=braid(v,j,z);c0=c0*a
    same(v,scale(p2(A,B),c0))
    b=A**-1*Q**3
    v={}
    for (i,j,k,l),x in p2(A,b).items():
        add(v,(i,l),x*cup.get((j,k),0))
    same(v,{})
    b=A**-1*Q**2;h=A**-1*Q
    v={}
    for (i,j,k,l),x in p2(A,b).items():
        for n in T:add(v,(i,n,l),x*T[n].get((j,k),0))
    v,a=braid(v,1,h**-1*b**-1)
    r={}
    for (n,l),x in m2(h**-1).items():
        for (i,j),y in T[n].items():add(r,(i,j,l),x*y)
    same(scale(v,kd(h**-1)),scale(r,a*kd(A)*kd(b)))
    print("second-order spin checks passed",flush=True)
def gc(a,b,x):
    if a==b:return p(x,4) if not a else x**0
    if a*b==0:return p(x,5 if a<b else 3)
    return p(x,5)*p(x,6) if a<b else p(x,2)*p(x,3)
def gs():
    for a in L:
        u=lambda h,j:gc(h,a,Z*Q**-j)
        assert not (u(0,0)*u(0,1)-u(-1,0)*u(1,1))
        assert not (u(-1,0)*u(1,3)-p(Z,5)*p(Z,6))
        for h,k in [(-1,0),(-1,1),(0,1)]:
            assert not (u(h,0)*u(k,2)-p(Z,5)*u(h+k,1))
    print("half-power cross identities passed",flush=True)
def base():
    for y in (Q,Q**2,Q**3):
        x=Z
        u=x**2+x**-2
        D=(u+y**2)*(u+y**-2)+2*d-3
        H=mu*(y**2+y**-2-x**2*Q**-6-x**-2*Q**6)
        k=s(x)/s(Q**3/x)
        M=(u-mu*k)*D-(mu-k*u)*H
        g0,g2=0,0
        for h in L:
            b=f(h,x)*gc(h,0,y/x)*gc(-h,0,y*x)
            g0+=b;g2+=b*((1+d)*u-W(h,x)/2)
        assert not (g0-D)
        assert not (g2-M)
    print("mixed (1,1) passed",flush=True)
if __name__=="__main__":
    spin2();gs();base()
