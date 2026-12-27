"""Verify the geometric certificates in Circular partitions of polygons.

Uses only Python 3 standard library integer arithmetic. The source vertices
are exact coefficient vectors over Q(sqrt(3)). Target vertices and disk
certificates use outward-rounded intervals.
"""
from collections import Counter
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**18
UNIT = 10**7

def require(test, name):
    if not test:
        raise ArithmeticError(name)

class Bound:
    """Closed interval [lo/SCALE,hi/SCALE]."""
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        require(isinstance(self.lo,int) and isinstance(self.hi,int)
                and self.lo <= self.hi, 'bad interval')

    def __add__(a,b):
        return Bound(a.lo+b.lo, a.hi+b.hi)

    def __neg__(a):
        return Bound(-a.hi, -a.lo)

    def __sub__(a,b):
        return a + (-b)

    def __mul__(a,b):
        p = [i*j for i in (a.lo,a.hi) for j in (b.lo,b.hi)]
        return Bound(min(p)//SCALE, -((-max(p))//SCALE))

    def __truediv__(a,b):
        require(b.lo>0, 'nonpositive denominator')
        return a * Bound((SCALE*SCALE)//b.hi, -((-SCALE*SCALE)//b.lo))

    def sqrt(a):
        require(a.lo>=0,'negative radicand')
        return Bound(isqrt(a.lo*SCALE), isqrt(a.hi*SCALE)+1)

def rat(a,b=1):
    return Bound((a*SCALE)//b,-((-a*SCALE)//b))

def plus(p,q):
    return tuple(x+y for x,y in zip(p,q))

def diff(p,q):
    return tuple(x-y for x,y in zip(p,q))

def det(p,q):
    return p[0]*q[1]-p[1]*q[0]

def sq(p):
    return p[0]*p[0]+p[1]*p[1]

# The source vertex (a,b,c) means (a/1000,b/1000+c sqrt(3)/6).
def templates():
    def row(x, triples):
        return [(x+u,y,t) for u,y,t in triples]
    hh=[(-1000,0,0),(1000,0,0),(1000,1550,0),(320,2000,0),
        (-320,2000,0),(-1000,1550,0)]
    ss=[(-320,2000,0),(320,2000,0),(500,2625,0),(0,2625,1),(-500,2625,0)]
    vv=[(0,1550,0),(680,2000,0),(500,2625,0),(0,2625,1),
        (-500,2625,0),(-680,2000,0)]
    hexagon=[(500,0,1),(0,0,2),(-500,0,1),(-500,0,-1),
             (0,0,-2),(500,0,-1)]
    cells={'P':[(0,0,0)]+hh[1:]+[hh[0]],
           'G':[(1500+a,2625,2+c) for a,b,c in hexagon],
           'D':row(1000,hexagon)}
    for i in range(1,23):
        cells[f'H{i}']=row(2000*i,hh)
    for i in range(9):
        cells[f'S{i}']=row(2000*i,ss)
    for i in range(1,5):
        cells[f'V{i}']=row(2000*i-1000,vv)
    for k,(i,j) in enumerate([(1,0),(1,1),(2,0),(2,1)],1):
        cells[f'E{k}']=[(a+1000*i+500*j,0,c+3*j) for a,b,c in hexagon]
    return cells

def reflect(z):
    a,b,c=z
    return -a,b,c

ONE=rat(1)
ZERO=rat(0)
RT3=rat(3).sqrt()
C=(ONE-rat(5).sqrt())/rat(4) # cos(108 degrees)
S=(ONE-C*C).sqrt()          # sin(108 degrees)

def image_reflect(p):
    x,y=p
    return C*x+S*y,S*x-C*y

def integer_root(n,degree):
    lo,hi=0,1
    while hi**degree<=n:
        hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**degree<=n:
            lo=m
        else:
            hi=m
    return lo

def positive_root(x,degree):
    require(x.lo>0,'nonpositive radius')
    return Bound(integer_root(x.lo*SCALE**(degree-1),degree),
                 integer_root(x.hi*SCALE**(degree-1),degree)+1)

def cmul(z,w):
    x,y=z
    u,v=w
    return x*u-y*v,x*v+y*u

def cpow(z,n):
    v=ONE,ZERO
    for _ in range(n):
        v=cmul(z,v)
    return v

def power(z,n,q=5):
    """Enclose z^(n/q), for z in the closed first quadrant, z != 0.

    For t in [0,.34] (q=5) or [0,.24] (q=7), arg((1+it)^q) increases from 0 to a value
    strictly between pi/2 and pi. Bisect its cross product with z.
    """
    end={5:34,7:24}[q]*SCALE//100
    a,b=cpow((ONE,Bound(end)),q)
    require(a.hi<0 and b.lo>0, 'angle endpoint')
    x,y=z
    require(x.lo>=0 and y.lo>=0,'wrong quadrant')
    def cross(k):
        return det(cpow((ONE,Bound(k)),q),z)
    if y.hi==0:
        t=ZERO
    else:
        lo,hi=0,end
        require(cross(lo).lo>0 and cross(hi).hi<0,'initial bracket')
        while hi-lo>10**5:
            mid=(lo+hi)//2
            test=cross(mid)
            if test.lo>0:
                lo=mid
            elif test.hi<0:
                hi=mid
            else:
                lo,hi=mid-10**6,mid+10**6
                break
        require(0<=lo<=hi<=end and
                cross(lo).lo>0 and cross(hi).hi<0,'final bracket')
        t=Bound(lo,hi)
    u=positive_root(sq(z),2*q)/(ONE+t*t).sqrt()
    return cpow((u,u*t),n)

def rows(name):
    for line in (HERE/name).read_text().splitlines():
        if line.strip():
            yield line.split()

def verify():
    cells=templates()
    moves={}
    for line in rows('moved.tbl'):
        a,b,x,y=map(int,line)
        z=a,b,0
        require(a>0 and z not in moves,'duplicate move')
        moves[z]=(rat(x,UNIT),rat(y,UNIT))
    require(len(moves)==8,'move list')
    disks={}
    for face,*data in rows('disks.tbl'):
        a,b,u,v,r=[rat(int(t),UNIT) for t in data]
        require(face not in disks and r.lo>0,('bad disk',face))
        disks[face]=(a,b),(u,v),r

    def target(z,cone=0):
        a,b,c=z
        if cone:
            x,y=power((rat(a,1000),rat(abs(c),6)*RT3),6,cone)
            return x,y if c>=0 else -y
        if a<0:
            return image_reflect(target(reflect(z)))
        if z in moves:
            return moves[z]
        if a==b==c==0:
            return ZERO,ZERO
        return power((rat(a,1000),rat(b,1000)+rat(c,6)*RT3),3)

    require(set(disks)==set(cells),'incomplete face list')
    used=Counter()
    for k,pts in cells.items():
        if k[0] in ('D','E'):
            continue
        used.update(pts)
        if k not in ('P','S0'):
            used.update(reflect(z) for z in pts)
    # Check that every modified vertex has its full star included.
    for z in moves:
        require(used[z]==(2 if z[1]==0 else 3),('incomplete star',z,used[z]))
    axis=[target((a,0,0)) for a in (0,1000,3000,5000)]
    require(all(b[0].lo>a[0].hi and b[1].lo==b[1].hi==0
                for a,b in zip(axis,axis[1:])), 'boundary order')

    smallest=[SCALE]*3
    edges=0
    for k,(inside,outside,r) in disks.items():
        cone={'D':5,'E':7}.get(k[0],0)
        gamma=rat(6,5) if cone==7 else rat(12884,10000)
        poly=[target(z,cone) for z in cells[k]]
        for j,p in enumerate(poly):
            q=poly[j-1]
            edge=diff(p,q)
            cross=det(edge,diff(inside,q))
            require(cross.lo>0,('center on wrong side',k,j))
            areas=[det(edge,diff(t,q)) for i,t in enumerate(poly)
                     if i not in (j,(j-1)%len(poly))]
            tests=[min(a.lo for a in areas),
                   (cross*cross-r*r*sq(edge)).lo,
                   (gamma*gamma*r*r-sq(diff(p,outside))).lo]
            require(min(tests)>0,('failed test',k,j,tests))
            smallest=[min(x,y) for x,y in zip(smallest,tests)]
            edges+=1
    print(len(disks),'disk witnesses,',edges,'oriented edges')
    print('Lower bounds in units of 10^-18')
    print('  vertex sidedness',smallest[0])
    print('  squared inradius test',smallest[1])
    print('  squared circumradius test',smallest[2])
    print('PASS  Boundary and pentagonal defects below 1.2884, heptagonal defects below 1.2.')


def verify_tables():
    """Unpowered representatives, elementary area bounds, and binomial tails."""
    rt2=rat(2).sqrt()
    def decimals(a):
        return rat(a,1000)

    raw=templates()
    protos=[
        ('H1',2000,ONE,rat(7756,10000),ONE,decimals(1266),rt2,rat(2)),
        ('S0',0,decimals(2424),rat(243058,100000),decimals(424),decimals(537),decimals(540),decimals(540)*decimals(540)),
        ('V1',1000,decimals(2245),decimals(2204),decimals(579),decimals(710),decimals(723),decimals(723)*decimals(723))]
    for key,offset,iy,oy,r,R,M,M2 in protos:
        vs=[(rat(a-offset,1000),rat(b,1000)+rat(c,6)*RT3) for a,b,c in raw[key]]
        I=(ZERO,iy)
        O=(ZERO,oy)
        require((R-r*rat(12884,10000)).hi<0,('unpowered ratio',key))
        for j,p in enumerate(vs):
            q=vs[j-1]
            v=diff(p,q)
            cross=det(v,diff(I,q))
            require(cross.lo>0 and (cross*cross-r*r*sq(v)).lo>=0,('unpowered inradius',key,j))
            require((sq(diff(p,O))-R*R).hi<=0,('unpowered circumradius',key,j))
            require((sq(diff(p,I))-M2).hi<=0,('unpowered M',key,j))
            require(sq(v).hi<=4*SCALE,('edge length',key,j))
            for i,z in enumerate(vs):
                require(sq(diff(z,p)).hi<=9*SCALE,('diameter',key,j,i))
                if i not in (j,(j-1)%len(vs)):
                    require(det(v,diff(z,q)).lo>=rat(24,100).hi,('area test',key,j,i))
    hexR=ONE/RT3
    table=[
        # |p-1|, r, R, M, D, 10^6 * upper e, 10^4 * cost bound
        (rat(2,5),ONE,decimals(1266),rt2,rat(46),8972,12866),
        (rat(2,5),decimals(424),decimals(537),decimals(540),rat(18),3341,12846),
        (rat(2,5),decimals(579),decimals(710),decimals(723),rat(9),12631,12760),
        (rat(2,5),rat(1,2),hexR,hexR,rat(16,5),25420,12702),
        (rat(1,5),rat(1,2),hexR,hexR,RT3,28868,12868),
        (rat(1,7),rat(1,2),hexR,hexR,rat(3),9828,11980)]
    for j,(p1,r,R,M,D,e,ratio) in enumerate(table):
        E=rat(e,10**6)
        err=p1*M*M/(rat(2)*(D-M))
        require(err.hi<E.lo,('error',j))
        cost=(R+E)/(r-E)
        require(cost.hi<rat(ratio,10000).lo,('ratio',j))
        length_sum=rat(5) if j<3 else RT3
        area_err=rat(2)*E*length_sum+rat(4)*E*E
        require(area_err.hi<rat(13,100).lo,('area perturbation',j))
    print('PASS  Unpowered table and all six binomial tail bounds verified.')

def verify_boundary():
    """Exact root bracket and strict inequalities in the boundary construction."""
    lo,hi,d=82247504359667524339,82247504359667524340,10**20
    def sign(t):
        return 8*t**4*(d+t)**2*d**2-(t**4+3*t*t*d*d+d**4)**2
    require(sign(lo)<0<sign(hi),'root bracket')
    t=Bound(rat(lo,d).lo,rat(hi,d).hi)
    rt2=rat(2).sqrt()
    gamma=(ONE+t)/rt2
    require((d+lo)**2 * 10**32 > 2*(d*12886844618704579)**2 and
            (d+hi)**2 * 10**32 < 2*(d*12886844618704580)**2,'Gamma bracket')
    s=(t+ONE/t)/rat(2)
    c=(ONE/t-t)/rat(2)
    Y=s*s-rat(1,4)
    require((s*(ONE-Y)-c*Y).lo>0,'center uniqueness')
    tc=((rat(5).sqrt()-ONE)/rat(2)).sqrt()
    eps=Bound(-1,1)
    # The supplied pi enclosure can be checked with Machin's identity.
    from fractions import Fraction
    def atan_inv(a):
        s=sum(Fraction((-1)**j,(2*j+1)*a**(2*j+1)) for j in range(24))
        return s, s+Fraction(1,49*a**49)
    al,ah=atan_inv(5)
    bl,bh=atan_inv(239)
    pi=Bound(3141592653589793238,3141592653589793239)
    require(pi.lo<SCALE*(16*al-4*bh) and SCALE*(16*ah-4*bl)<pi.hi,'pi')
    def cs(deg):
        # Alternating Taylor bound. After j=13 the two omitted terms
        # are each less than 10^-18 for 0 <= x <= 1.6.
        x=deg*pi/rat(180)
        require(0<=x.lo<=x.hi<=16*SCALE//10, 'trigonometric range')
        c, s=ONE,x
        a, b=ONE,x
        for j in range(1,14):
            a=-a*x*x/rat(2*j*(2*j-1))
            b=-b*x*x/rat(2*j*(2*j+1))
            c, s=c+a,s+b
        return c+eps,s+eps
    def tangent(deg):
        c,s=cs(deg)
        return s/c
    def lt(*args):
        require(all(a.hi<b.lo for a,b in zip(args,args[1:])),
                ('not strictly increasing:',[(q.lo,q.hi) for q in args]))
    def m(x):
        return rat(x,1000)
    def angle(x,n):
        lt(tangent(rat(n,2*10**8)),x,tangent(rat(n+1,2*10**8)))
    angle(tc,7634541525)
    angle(t,7887288765)
    lt(m(786),tc,t,m(823))
    Gc=(rat(3)+rat(5).sqrt())/rat(4)
    lt(rat(2)*Gc,m(2620))
    lt(tc*tc,m(620))
    # Final projected-length inequality for a quadrilateral.
    for j in (76,87):
        co,si=cs(rat(3*j-210))
        x=RT3/rat(2)/tangent(rat(j,2))+rat(1,2)+si+tc*co
        lt(m(2660),x)
    co,si=cs(rat(38))
    lt(RT3/rat(4)*co/si/si/si,rat(9)*cs(rat(18))[1])
    lt(tangent(rat(49)),ONE/tc)
    print('PASS  Critical parameters and endpoints of the projection estimate.')

    T=tangent(rat(54))
    low=tangent(rat(27))
    def mate(x):
        return (T-x)/(ONE+x*T)
    def side(x):
        return x*x*x/(ONE+x*x)
    def ratio(x,y):
        return (x+y)/(ONE/x+mate(y))
    def heights(x,y):
        base=rat(2)*((y*direction(x)[1])*(y*direction(x)[1])-ONE).sqrt()
        return base-x,base-ONE/x
    tmax=m(823)
    L=ONE/(tmax*(ONE+tmax*tmax))
    R=side(tmax)
    lt(T,m(1380),(L+R)/(ONE-L*R))
    lt(low,heights(ONE,gamma)[0])
    lt(low,m(510))
    a=(ONE-tc)/(ONE+tc)
    co,si=direction(tc)
    lt(m(119),a,m(120))
    lt(co,m(237))
    lt(si,m(973))
    lt(m(2500),si/(tc*tc*tc*tc))
    lt(m(270)*(ONE+T*T),m(800))
    lt(m(300),side(tc),R,m(333))
    lt(m(710),mate(m(333)),mate(m(300)),m(790))
    lt(m(380),ratio(tc,m(300)),ratio(tmax,m(333)),m(610))
    lt(ONE/tc+m(1080),m(2360))
    lt(rat(2)*m(1000)-m(214),ONE+tc)
    lt((ONE/tc-tc)/rat(2),m(244))
    lt((m(1420)*m(1420)-ONE).sqrt(),m(1010))
    zz=tc*tc
    initial=a+m(270)*zz
    lt(initial,m(287),tc*tc*tc*tc*tc)
    lt(mate(a),m(1080),m(1110),heights(tc,m(1420))[0])
    lt(mate(initial),m(783),tc)
    lt(m(385),ratio(tc,a),m(386))
    lt(m(522),ratio(tc,initial),m(523))
    lt(m(523),m(390)+m(240)*zz)
    lt(m(1080),tangent(rat(95,2)))
    for z in ZERO,m(620):
        p=m(120)+m(270)*z
        lt(p*p,(ONE-z)*(m(55)+m(237)*z+z*z*z/rat(8)))
    lt(m(2360)*m(390),ONE)
    lt(m(2360)*m(240),tc)
    lt(m(2360)*m(610),ONE+tc*tc)
    lt(m(1510)*m(237),m(360))
    lt(m(2360)*m(237),m(560))
    lt(m(560),m(1780)*m(380))
    lt((ONE+m(333)*m(333)).sqrt(),tc+m(280))
    print('PASS  Boundary heights, openings, scales, corner and separation bounds.')

def span(a,b,d=1000):
    return Bound(rat(a,d).lo,rat(b,d).hi)

def times(k,z):
    return k*z[0],k*z[1]

def direction(t):
    x=ONE-t*t
    y=t+t
    m=ONE+t*t
    return (x/m,y/m)

def bounds_to_text(z):
    """Report a six-place decimal interval without any floating point."""
    d=SCALE//10**6
    def decimal(x):
        return ('-' if x<0 else '')+str(abs(x)//10**6)+'.'+str(abs(x)%10**6).rjust(6,'0')
    return '['+decimal(z.lo//d)+','+decimal(-((-z.hi)//d))+']'

def verify_tangency():
    two=rat(2)
    T=rat(24,25)
    cot=ONE/T
    a=rat(11,100)
    gam=span(128868,128869,10**5)
    gx=(cot+(ONE-a)/(ONE+a))*(ONE+T*T).sqrt()/two
    u=(ONE+cot*cot).sqrt()
    require(gx.hi<rat(1278,1000).lo and
            (u-gx).lo>0 and (u-gx).hi<(gx-ONE).lo,'bridge radius')
    data={}
    def add(name,z,lo,hi):
        if name in data:
            old=data[name]
            data[name]=Bound(min(old.lo,z.lo),max(old.hi,z.hi))
        else:
            data[name]=z
        require(z.lo>rat(lo,1000).hi and z.hi<rat(hi,1000).lo,
                (name,bounds_to_text(z),lo,hi))

    for j in range(8220,10000):
        t=span(j,j+1,10000)
        k=t*t
        s=(t+ONE/t)/two
        Y=(gam*gam-s*s).sqrt()
        lam=two*T*k/(ONE+k+((ONE+k)*(ONE+k)+rat(4)*T*T*k).sqrt())
        x=(lam+a)/(cot+(ONE-a)/(ONE+a))
        A=k+lam-x*(cot-ONE)
        B=k*(lam-x*(cot+ONE))
        b=((A*A-rat(4)*B).sqrt()-A)/two
        U=direction(t)
        L=cmul(U,direction(lam))
        R=cmul(U,direction(-lam/k))
        q=times(t+lam,U)
        zL=plus(q,times(lam+a,L))
        zR=plus(q,times(lam+b,R))
        I=plus(q,times(x,cmul((cot,ONE),R)))
        add('lambda',lam,320,410)
        add('lambda/k',lam/k,400,490)
        add('q_x',q[0],-1,230)
        add('q_y',q[1],1100,1410)
        add('q_y/k',q[1]/k,1390,1680)
        add('zL_x',zL[0],-360,45)
        add('zL_y',zL[1],1510,1780)
        add('zR_x/k',zR[0]/k,340,900)
        add('zR_y/k',zR[1]/k,1760,1970)
        add('I_x-x',I[0]-x,-300,110)
        add('(I_x+x)/k',(I[0]+x)/k,270,860)
        add('I_y-x',I[1]-x,1200,1540)
        add('I_y+x',I[1]+x,1670,2100)
        for key,z in [('q',q),('zL',zL)]:
            add('R_left_'+key,sq(diff(z,(-s,Y))).sqrt(),0,1288)
        for key,z in [('q',q),('zR',zR)]:
            add('R_right_'+key,sq(diff(z,(s*k,Y*k))).sqrt()/k,0,1200)
        if j<8230:
            # At the first separator (t=tau).
            add('initial q_x',q[0],218,225)
            add('initial q_y',q[1],1120,1135)
            add('initial zL_x',zL[0],30,45)
            add('initial zL_y',zL[1],1510,1540)
            add('initial zR_x',zR[0],590,610)
            add('initial zR_y',zR[1],1300,1340)
            add('initial I_x-x',I[0]-x,85,110)
            add('initial I_y+x',I[1]+x,1670,1700)
    print('Tangent collar, 1780 intervals of width 10^-4')
    for key,z in data.items():
        print('  ',key,bounds_to_text(z))
    print('PASS  All tangent-collar inequalities verified.')


if __name__=='__main__':
    verify_boundary()
    verify_tables()
    verify()
    verify_tangency()
