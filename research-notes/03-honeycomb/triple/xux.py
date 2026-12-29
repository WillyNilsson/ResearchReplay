"""Finite exact source/cup certificate for xux.md. Python3, SymPy."""
from sympy.polys.domains import QQ
K=QQ.cyclotomic_field(16)
Q=K.unit
q=Q**2;k=Q**6;c=(Q**3+Q**-3)/2
r=lambda m:Q**3*k**m+Q**(1-6*m)
from collections import defaultdict
from functools import lru_cache
# sparse expansion of monomials with exponent tuple
@lru_cache(None)
def single(move,word):
 n=len(word)
 d={'E':1,'F':-1,'H':2,'J':-2}[move]
 g=k if abs(d)==1 else Q**4
 charges=0;rets=[]
 for j,s in enumerate(word):
  if abs(s+d)<=1:
   factor=1
   if d==1 and s==-1:factor=Q**-3
   if d==-1 and s==1:factor=Q**3
   rets.append((word[:j]+(s+d,)+word[j+1:],factor*g**charges,j,-d if abs(d)==1 else 0))
  charges+=s
 return rets
@lru_cache(None)
def expand(op,word,angle=True):
 n=len(word)
 if not op:return {(word,(0,)*n):1}
 out=defaultdict(lambda:K.zero)
 for (src,w),val in expand(op[1:],word,angle).items():
  for tgt,f,j,q0 in single(op[0],src):
   out[tgt,w[:j]+(w[j]+q0,)+w[j+1:] if angle else (0,)*n]+=f*val
 return {k:v for k,v in out.items() if v}
U=[(c*k,'EEJ'),(c/k,'HFF'),(-2*c*c*Q**3,'EHFJ'),(c*q,'EJEHJ')]
X=[(1,'F'),(Q**4,'EJ')]
XX=[(a*b*l/r(1)/r(2),u+v+w)for a,u in X for b,v in U for l,w in X]
UX=[(b*l/r(2),v+w)for b,v in U for l,w in X]
def spins(l,r0):
 if l==0:return [((1,1,1),1)]
 if l==1:return [((1,)*r0+(0,)+(1,)*(3-r0),1)]
 return [((1,)*r0+(a,-a)+(1,)*(3-r0),q**a)for a in [1,-1]]
def terms(l,r0,ops=XX):
 out=defaultdict(lambda:K.zero)
 for w,w0 in spins(l,r0):
  for f,t in ops:
   for (v,p),c0 in expand(t,w).items():
    if min(v)>=0:
     j=tuple(j for j,a in enumerate(v)if a)
     out[j,p]+=c0*w0*f
 return {k:v for k,v in out.items() if v}

def sources():
 for n in range(3,8):
  for i in range(n-2):
   w=(0,)*i+(1,)*3+(0,)*(n-i-3)
   out=defaultdict(lambda:K.zero)
   for a,op in XX:
    for key,v in expand('J'+op,w,False).items():out[key]+=a*v
   for j,d in enumerate((1,-2,1)):
    y=(0,)*(i+j)+(1,)+(0,)*(n-i-j-1)
    for key,v in expand('J',y,False).items():out[key]-=d*v
   assert not any(out.values())
  expand.cache_clear();single.cache_clear()
  print("source verified length",n,flush=True)
def exterior():
 for l in range(4):
  cup=terms(2,l);vac=defaultdict(lambda:K.zero,terms(1,l))
  for ((j,),p),a in terms(0,0).items():vac[(j+(j>=l),),p[:l]+(0,)+p[l:]]-=a
  dist=lambda j,p:((j-(j>l),),p[:l]+(p[l]+p[l+1],)+p[l+2:])
  C=defaultdict(lambda:K.zero)
  for ((j,),p),v in cup.items():C[dist(j,p)]+=v
  for key,v in vac.items():C[key]+=v*(2*c)
  assert not any(C.values())
  expected=[K.zero]*5
  idx=[i for i in range(5) if i not in (l,l+1)]
  u=q+q**-1-1
  if l==1:
   expected[idx[-1]]=-2*c*u
   expected[idx[1]]=2*c*u
  elif l==2:
   expected[idx[0]]=-2*c*u
   expected[idx[1]]=-expected[idx[0]]
  for ((j,),p),a in cup.items():expected[j]-=a
  assert not any(expected)
  print("collision and flat cup checked",l,flush=True)
 x=[K.one,-2*K.one,K.one]
 for ((j,),p),a in terms(0,0).items():x[j]-=a
 assert not any(x)
if __name__=="__main__":
 exterior()
 sources()
