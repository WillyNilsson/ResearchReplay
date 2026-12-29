"""Exact local algebra for triple-strip identity. Python 3 and SymPy."""
from collections import defaultdict
from functools import lru_cache
from sympy.polys.domains import QQ

K = QQ.cyclotomic_field(16)
Q = K.unit
q, i, z, k = Q**2, Q**4, Q**3, Q**6
c = (z+z**-1)/2
t = q+q**-1-1
v = 1-q**-1
def r(m):
    return z*k**m+i*z**-1*k**(-m)

ports = dict(zip("ABCDabcde",[(0,0),(0,1),(1,0),(1,1),(0,-1),
                               (-1,0),(-1,1),(1,-1),(-1,-1)]))
label = {p:a for a,p in ports.items()}
d = {"E":1,"F":-1,"H":2,"J":-2}
d.update({a:m-t for a,(t,m) in ports.items()})

@lru_cache(None)
def charge(w):
    return sum(d[g] for g in w)

def coeff(g,m):
    if g=="E": return z**-1 if m==-1 else int(m==0)
    if g=="F": return z if m==1 else int(m==0)
    return int((g=="J" and m==1) or (g=="H" and m==-1))

@lru_cache(None)
def through(g,a,m):
    """Expand g M_a, on the sector of charge m AFTER the product."""
    t0,s0 = ports[a]
    u = k if g in "EF" else i
    w = d[g]
    out = [(u**s0,a+g)]
    if coeff(g,s0):
        out.append((coeff(g,s0),label[t0,s0+w]))
    if coeff(g,t0-w):
        out.append((-coeff(g,t0-w)*u**m,label[t0-w,s0]))
    return out

def step(w,n,vac):
    """Expand one relation on ket input of charge n."""
    if vac and w.endswith(("J","H")): return
    if vac and w.endswith("A"):
        yield 1,w[:-1]
        return
    for j,(g,a) in enumerate(zip(w,w[1:])):
        if g not in ports and a in ports:
            for coef,e in through(g,a,n+charge(w[j:])):
                yield coef,w[:j]+e+w[j+2:]
            return
    start = next((j for j,g in enumerate(w) if g not in ports),len(w))
    for j in range(start,len(w)-1):
        p = w[j:j+2]
        head,tail = w[:j],w[j+2:]
        m = n+charge(tail)
        if p in ("JJ","HH"): return
        if p in ("JF","EH"):
            yield -i,head+p[::-1]+tail
            return
        if p=="JH":
            yield -1,head+"HJ"+tail
            yield m%2,head+tail
            return
        if p=="EF":
            yield k**-1,head+"FE"+tail
            yield z*(k**(2*m)-1)/(k**2-1),head+tail
            return
    if vac and (h:=w.rfind("H"))>w.rfind("F"):
        # Move the last H to the vacuum across a word in E,J.
        coeff0 = 1
        for j in range(h+1,len(w)):
            if w[j]=="J":
                yield coeff0*(charge(w[j+1:])%2),w[:h]+w[h+1:j]+w[j+1:]
            coeff0 *= -1 if w[j]=="J" else i
        return

    if vac and start and w[start-1]=="A":
        # A W p = W p - [W,A]p
        head,tail = w[:start-1],w[start:]
        yield 1,head+tail
        for j,g in enumerate(tail):
            for coef,e in through(g,"A",charge(tail[j:]))[1:]:
                yield -coef,head+tail[:j]+e+tail[j+1:]
        return
    yield 1,w

def collect(terms):
    out = defaultdict(lambda:K.zero)
    for a,w in terms:
        out[w] += a
    return tuple((a,w) for w,a in out.items() if a)

@lru_cache(None)
def expand(w,n,vac):
    rhs = tuple(step(w,n,vac))
    if rhs==((1,w),):
        return rhs
    return collect((a*b,y) for a,x in rhs if a for b,y in expand(x,n,vac))

def M(*factors):
    out = [(1,"")]
    for V in factors:
        if isinstance(V,str): V = [(1,V)]
        if not isinstance(V,list): V = [(V,"")]
        out = [(a*b,x+y) for a,x in out for b,y in V]
    return out

def check(name,n,T,vac=False):
    assert not vac or n==0
    assert len({charge(w) for a,w in T})==1
    R = collect((a*b,y) for a,x in T for b,y in expand(x,n,vac))
    assert not R,(name,len(R),R[:2])
    print("verified",name,n,flush=True)

U = [(q**3*c,"EEJ"),(q**-3*c,"HFF"),(-2*c*c*z,"EHFJ"),(q*c,"EJEHJ")]
X = [(1,"F"),(i,"EJ")]
Y = M((z**-1-i*z)**-1,[(1,"JE"),(-1,"F")])

R2 = [(1,"JEJE"),(-v,"FJE"),(1,"FF")]
R3 = M([(1,"JE"),(-q,"F")],R2)
R1 = M(i/t,"H",R3)
R0 = M(-v**-1,"H",R2)
U0 = [(1,"aAB"),(i,"BAa"),(-1,"AaB"),(-i,"ABa"),(-t,"aB"),(-i*t,"Ba")]
U1 = [(1,"aBB"),(i,"BaB"),(-1,"BBa")]
chi = M(r(2)**-1,X,"BBB")+M("BBB",Y)+M("DBB")+M("BDB")+M("BBD")
Lplus = M((1+q)**-1,[(1,"E"),(q,"HF")])
R2plus = [(1,"HFHF"),(q-1,"EHF"),(1,"EE")]
Ut = [(q**3*c,"EEJ"),(q**-3*c,"HFF"),(-2*c*c*z,"HEJF"),(k*c,"HJFHF")]
def tests():
    assert r(0)+r(1)==K.zero
    check("J U J",4,M("J",U,"J"))
    check("J[U,A]",2,M("J",U,"A")+M(-1,"JA",U))
    check("JXJ",3,M("J",X,"J"))
    for m in range(1,5):
        check("XC",m,M(X,"C")+M(-1,"C",X)+M(-1,"JD")+M(i*k**(m-2),"JA"))
        check("AX",m,M("A",X)+M(-1,X,"A")+M(-r(m-1),"C")
              +M(-i*k**(m-1)/z,"Jb")+M("JB"))
    check("Lplus",0,Lplus+M(-1,"A",Lplus)+M(-1,"B"),True)
    check("R2plus",0,R2plus+M(-1,"A",R2plus),True)
    check("Ut BB",0,M(Ut,"BB")+M(-1,"BB")+M(-1,"BA",Lplus)+M("AB",Lplus)
          +M(-k*c,"aB",R2plus)+M(-c/k,"Ba",R2plus),True)
    check("Y",0,Y+M(-1,"A",Y)+M(-1,"C"),True)
    check("R2",0,R2+M(-1,"A",R2),True)
    check("U chi",0,M("J",U,chi)+M(-1,"JBB")+M("JABB")
          +M(2*i*c*c*Q,U0,R0)+M(c*t*z,U1,R1)+M(c*z,"BBB",R3),True)


def local():
    # Test the unnormalized R at seven points for e^(iu).
    spins = (1,0,-1)
    pairs = [(m,n) for m in spins for n in spins]
    sin = lambda n: (Q**n-Q**(-n))/(2*i)
    for n in range(7):
        a,b = sin(2)*sin(3-n),sin(2)*sin(n)
        w,den = sin(3-n)*sin(n),sin(2+n)*sin(3+n)
        C,D = sin(3-n)*sin(2-n),sin(n)*sin(n-1)
        R = defaultdict(lambda:K.zero)
        def block(idx,M):
            for j,row in zip(idx,M):
                for l,x in zip(idx,row):
                    R[pairs[j],pairs[l]] = x
        block((0,8),((C,0),(0,C)))
        for idx in ((1,3),(5,7)):
            block(idx,((w,a),(a,w)))
        block((2,4,6),((D,b/q,C+D/q**2),(b*q,den,b/q),(C+D*q**2,b*q,D)))
        for g in "EFJH":
            u = k if g in "EF" else i
            f = Q**(-n*d[g]) if g in "EF" else 1
            r0 = d[g]
            for t,h in pairs:
                for s,j in pairs:
                    lhs = (coeff(g,s)*R[(t,h),(s+r0,j)] +
                           u**s*f*coeff(g,j)*R[(t,h),(s,j+r0)])
                    rhs = (f*coeff(g,h-r0)*R[(t,h-r0),(s,j)]+
                           u**h*coeff(g,t-r0)*R[(t-r0,h),(s,j)])
                    assert lhs==rhs,(n,g,t,h,s,j)
    print("verified local covariance",flush=True)


if __name__=="__main__":
    local()
    tests()
