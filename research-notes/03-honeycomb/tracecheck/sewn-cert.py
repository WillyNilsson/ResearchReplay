
"""Exact local factors for sewn.md. Requires SymPy and hybrid-cert.py."""
from pathlib import Path
from runpy import run_path
globals().update({k:v for k,v in run_path(str(Path(__file__).with_name('hybrid-cert.py'))).items() if not k.startswith('_')})
def samepoly(a,b):
    assert not (a-b)
def C(v,r):
    return p(v*r,5)*p(v*r,6)
def Tk(h,v):
    if not h:return -p(v,3)
    if h==1:return v**0
    return p(v,2)*p(v,3)
def check():
    r=Z
    u=Q**3/r
    samepoly(f(1,r)*gc(1,-1,u/r),mu*s(r)/s(Q**3/r)*C(r,r))
    samepoly((r**2+r**-2)-mu*d*s(r**2/Q),(1+d)*(r**2+r**-2)-W(1,r)/2)
    x=A;r=B;u=B**-1*Q**3
    for a in L:
        samepoly(gc(1,a,x*r**-1)*gc(-1,a,x*r)*Tk(a,x*u**-1), C(x,r)*Tk(a,x*r**-1))
        left=gc(a,-1,u*x**-1)*gc(-a,-1,u*x)
        right=C(x,r)*C(x**-1,r)*gc(a,-1,r*x**-1)*gc(-a,-1,r*x)
        for h,e,v in [(a,1,r*x**-1),(a,-1,r**-1*x**-1)]:
            sign,num,den=entry(0,h,e)
            left=left*sign
            for j in num:left=left*p(v,j)
            for j in den:right=right*p(v,j)
        samepoly(left,right)
    print("sewn freezing identities passed",flush=True)
if __name__=="__main__":check()
