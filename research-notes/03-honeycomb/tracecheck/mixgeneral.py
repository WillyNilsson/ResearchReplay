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
 if theta[i] or theta[j]!=theta[y]:return
 ports=ports[x:]+ports[:x]
 theta=np.r_[theta[x:],theta[:x]+6]*np.pi/8
 i,j,y=i-x,j-x,y-x
 x=0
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
 u=np.exp(1j*(theta-3*np.pi/8))
 L=u.real/eta+u.imag/(2*np.sin(3*np.pi/8));R=u.real/eta-u.imag/(2*np.sin(3*np.pi/8))
 s=theta[j]
 km=np.sqrt(2)*np.sin(s-theta);kp=-km
 outer=list(range(y+1,m));inner=list(range(i+1,j))
 capacity=triple=bare=0
 def delta(a,b,z):
   return sum(t for q,t in mass[a,b] if z&q)
 for v,w in mass[x,y]:
  for z,p in mass[i,j]:
   if v&z:continue
   C=0
   for c in outer:
    for d in range(m):
     if d==c:continue
     coeff=R[c]*(np.sqrt(2)*np.cos(s-theta[d]) if d<c else np.sin(theta[d]-s)-np.cos(theta[d]-s))
     C+=coeff*(delta(c,d,v) if d in outer else H[c,d])
   for d in inner:
    for c in range(m):
     if d==c:continue
     coeff=L[d]*(np.sqrt(2)*np.cos(s-theta[c]) if c>d else np.sin(s-theta[c])-np.cos(s-theta[c]))
     C+=coeff*(delta(c,d,z) if c in inner else H[c,d])
   bare+=w*p
   capacity+=w*p*C
 def zz(a,b,c,d,e,f):
   return sum(w*p*t for v,w in mass[a,b] for z,p in mass[c,d] if not v&z for q,t in mass[e,f] if not q&(v|z))
 for a,c in enumerate(outer):
  for d in outer[:a]:
    triple+=R[c]*kp[d]*zz(x,c,i,j,y,d)
 for a,c in enumerate(inner):
  for d in inner[:a]:
    triple+=L[d]*km[c]*zz(i,d,j,c,x,y)
 for c in outer:
  for d in inner:
    triple-=R[c]*km[d]*zz(x,c,i,y,j,d)
    triple-=L[d]*kp[c]*zz(i,d,x,j,y,c)
 diff=H[i,j]-H[x,j]-H[i,y]+H[x,y]
 match=eta*((R[j]+L[j])*bare+eta*(capacity+triple))
 print(len(D),x,i,j,y,'s',round(s*8/np.pi),np.round([diff,match,bare,capacity,triple,diff-match],10),flush=True)
 assert abs(diff-match)<1.e-8
if __name__=="__main__":
 for n,h,k,l in [(4,1,0,5),(4,2,0,6),(5,2,0,7),(4,3,0,6),(6,2,1,7)]:
  D=simplex(n,h,k,l)
  m=sum(1 for v,w in graph(D).items() for u in w if u not in D)
  for a in range(n-k-1):
    for j in range(a+2,m-1):
      paircalc(D,a,a+1,j,j+1)
