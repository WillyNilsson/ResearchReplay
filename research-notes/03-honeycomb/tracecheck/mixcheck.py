import numpy as np
from collections import defaultdict
def graph(D):
  ll=defaultdict(list)
  for a,b,c in D:
    for m in ((a,b,1-c),(a+2*c-1,b,1-c),(a,b+2*c-1,1-c)):
      ll[a,b,c].append(m)
  return ll
def pos(v):
  a,b,c=v
  return a+(1+c)/3+(b+(1+c)/3)*np.exp(1j*np.pi/3)
eta=2*np.cos(3*np.pi/8)
rho=.5/np.cos(np.pi/8)
def simplex(n,h,k,l):
 return [(a,b,c) for a in range(n) for b in range(h) for c in range(2) if k<=a+b+c<l]
def paircalc(D,x,i,j,y,dump=False):
 idx={v:i for i,v in enumerate(D)}
 l=graph(D)
 ports=[(v,w) for v in D for w in l[v] if w not in idx]
 ori=np.array([pos(w)-pos(v) for v,w in ports])
 theta=np.rint(np.angle(ori*1j)*3/np.pi).astype(int)%6
 zz=np.array([.5*(pos(w)+pos(v)) for v,w in ports])
 order=np.lexsort((((-1j*zz/ori).real),theta))
 ports=[ports[p] for p in order]
 theta=theta[order];zz=zz[order]
 if dump:print('theta',theta,'zz',np.round(zz,2))
 assert not theta[y]
 theta=np.where(np.arange(len(theta))<x,6,theta)
 pmap={p:i for i,p in enumerate(ports)}
 m=len(ports)
 mass=defaultdict(list)
 H=np.zeros((m,m))
 def walk(v,prev,seen,w):
    if (v,prev) in pmap:pass
    if v not in idx:
      c=pmap[prev,v]
      H[a,c]+=w
      mass[a,c].append((seen,w))
      return
    bit=1<<idx[v]
    if seen&bit:return
    seen|=bit
    for t in l[v]:
      if t!=prev:walk(t,v,seen,w*rho)
 for a,(v,w) in enumerate(ports):walk(v,w,0,1.)
 u=np.exp(1j*np.pi/8*(theta-3))
 L=u.real/eta+u.imag/(2*np.sin(3*np.pi/8));R=u.real/eta-u.imag/(2*np.sin(3*np.pi/8))
 outer=list(range(y+1,m))+list(range(x))
 capacity=tangent=triple=bare=0
 for s,w in mass[x,y]:
   C=np.sqrt(2)*sum(R[c]*H[c,x:y+1].sum() for c in outer)
   for e,c in enumerate(outer):
    for d in outer[:e]:
      coef=(np.sqrt(2)-1)*R[c]*R[d]+np.sqrt(2)*R[d]*L[c]-R[c]*L[d]
      assert coef>=-1.e-10
      C+=coef*sum(t for q,t in mass[c,d] if s&q)
   for z,p in mass[i,j]:
    if not s&z:
     bare+=w*p
     capacity+=w*p*C
 for e,c in enumerate(outer):
  for d in outer[:e]:
    if R[c]*L[d]<1.e-12:continue
    for s,w in mass[x,c]:
     for z,p in mass[i,j]:
      if not s&z:
       triple+=R[c]*L[d]*w*p*sum(t for q,t in mass[y,d] if not (s|z)&q)
 diff=H[i,j]-H[x,j]-H[i,y]+H[x,y]
 match=eta*(bare+eta*(capacity+triple))
 print(len(D),x,i,j,y,np.round([diff,match,bare,capacity,triple,diff-match],10),flush=True)
 assert abs(diff-match)<1.e-8
if __name__=="__main__":
 for n,h,k,l in [(4,1,0,5),(4,2,0,6),(5,2,0,7),(6,2,0,8),(4,3,0,6),(6,2,1,7),(6,3,0,8)]:
  D=simplex(n,h,k,l)
  for a in range(n-k-3):
    for j in range(a+2,n-k-1):
      paircalc(D,a,a+1,j,j+1)
