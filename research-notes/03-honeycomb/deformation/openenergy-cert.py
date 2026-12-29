"""Exact scalar algebra for the beta near 2 contour."""
import sympy as s
x=s.symbols('x')
def ch(t):
    j=int(2*t); assert j==2*t
    return (x**j+x**(-j))/2
def sh(t):
    j=int(2*t); assert j==2*t
    return (-x**j+x**(-j))/2
def channels(sign):
    return s.cancel((ch(4)-ch(3)+ch(2)+sign*(1-2*ch(1)))/sh(4))
M=[channels(g) for g in [1,-1]]
def Xi(t,sign):
    t=abs(t)
    return s.cancel(ch(t)/channels(sign)-sh(t)-sh(max(t-1,0))-(2*sign-1)*sh(max(t-3,0)))
def Pt(t):return sh(t)+sh(t-1)
def E(u,v):return s.cancel((2*ch(1)-1)*Pt(u)*Pt(v)/sh(4)-sh(max(u+v-3,0)))
def even(u,v):
    return s.cancel((ch(u)*Pt(v)+ch(v)*Pt(u)
                 -(sh(abs(u-v))+Pt(u+v))/2
                 -(M[0]+M[1])*Pt(u)*Pt(v)/2
                 +sh(max(u+v-3,0))/2))
C={(1,1):1,(1,2):s.Rational(7,8),(2,2):s.Rational(2,5)}
def odd(u,v,sign):
    return s.cancel((Xi(u-v,sign)-Xi(u+v,sign))/2+sign*C[min(u,v),max(u,v)]*E(u,v))

def certify(p,d):
    # At x=1 remove (1-x) powers ensuring positive through both endpoints.
    r=s.cancel(p/(1-x)**d)
    f,g=map(lambda a:s.Poly(a,x,domain=s.QQ),s.fraction(r))
    assert f.eval(0)*g.eval(0)>0 and f.eval(1)*g.eval(1)>0
    assert f.count_roots(0,1)==0 and g.count_roots(0,1)==0
    print('positive', d,f.degree(),g.degree())
for a in [0,1,-1]:
    indices=[1,1.5,2] if a==0 else [1,2]
    A=s.Matrix([[even(u,v) if a==0 else odd(u,v,a) for v in indices]for u in indices])
    assert not A.atoms(s.Float)
    for d in range(1,len(indices)+1):certify(A[:d,:d].det(method='domain-ge'),d)

w,y=s.symbols('w y',real=True)
r=s.sqrt(2)
c=s.cos(s.pi/4)
for u,v in [(s.Integer(1),s.Integer(1)),(s.Integer(1),s.Rational(3,2)),(s.Rational(3,2),s.Rational(3,2)),(s.Integer(1),2-w),(s.Rational(3,2),2-w),(2-w,2-w)]:
    N=D=s.Integer(1)
    for a in [u,u-1]:
        for b in [v,v-1]:
            k=s.cos(s.pi*(a+b)/4);p=s.cos(s.pi*(a-b)/4)
            if k==p:continue
            def J(z):return ((y+1)**2+r*(y+1)*z+z**2-s.Rational(1,2))
            N*=J(p)*(y+1+k)
            D*=J(k)*(y+1+p)
    coeff=s.Poly(N.subs(w,0)-D.subs(w,0),y).all_coeffs()
    print(u,v,'y-1',len(coeff),[float(q.subs(w,0).evalf(5)) for q in coeff])
    for q in coeff:
        at0=s.simplify(q.subs(w,0))
        if at0<=0:
            assert u==v==2-w and q==coeff[-1]
            d=N.subs(y,0)-D.subs(y,0)
            print(s.simplify(s.diff(d,w).subs(w,0)),s.simplify(s.diff(d,w,2).subs(w,0)))
