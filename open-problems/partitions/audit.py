"""Independent numerical audit from the paper's tables. Does not import check.py."""
from pathlib import Path
import re
import mpmath as mp
mp.mp.dps=75
d=Path(__file__).parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
txt=(d/'round.tex').read_text()
D=mp.mpf
I=mp.j
one=D(1)
root=mp.sqrt(3)
k=root/6
tabs=txt.split(r'\section{Rational certificate}')[1]
allmoves={}
disks={}
for line in tabs.splitlines():
    if re.match(r'\d+&',line):
        ws=list(map(int,line.replace(r'\\','').split('&')))
        for x,y,a,b in [ws[:4],ws[4:]]:
            allmoves[(x,y)]=(a,b)
    if re.match(r'^\$[A-Z].*\$&\d',line):
        name,*values=line.replace(r'\\','').split('&')
        label=re.sub('[^0-9A-Z]','',name)
        disks[label]=list(map(int,values))
assert {(int(x),int(y)):(int(a),int(b)) for x,y,a,b in [line.split() for line in (d/'moved.tbl').read_text().splitlines()]}==allmoves
assert {label:list(map(int,v)) for label,*v in [line.split() for line in (d/'disks.tbl').read_text().splitlines()]}==disks
moves={(a+I*b)/1000:(x+I*y)/10**7 for (a,b),(x,y) in allmoves.items()}
for z,w in list(moves.items()):moves[-mp.conj(z)]=mp.exp(I*3*mp.pi/5)*mp.conj(w)
def power(z):
    for a,b in moves.items():
        if abs(z-a)<D('1e-50'):return b
    return z**(D('.6'))
H=[-1,1,1+I*D('1.55'),D('.32')+I*2,-D('.32')+I*2,-1+I*D('1.55')]
S=[-D('.32')+I*2,D('.32')+I*2,D('.5')+I*D('2.625'),I*(D('2.625')+k),-D('.5')+I*D('2.625')]
V=[I*D('1.55'),D('.68')+I*2,*S[2:],-D('.68')+I*2]
def hexagon(c):
    return [c+mp.exp(I*mp.pi*(2*j+1)/6)/root for j in range(6)]
fam={'P':[0]+H[1:]+H[:1],'G':hexagon(D('1.5')+I*(D('2.625')+2*k))}
for j in range(1,23):fam['H'+str(j)]=[2*j+z for z in H]
for j in range(9):fam['S'+str(j)]=[2*j+z for z in S]
for j in range(1,5):fam['V'+str(j)]=[2*j-1+z for z in V]
def cr(a,b):return mp.im(mp.conj(a)*b)
shape={n:[power(z) for z in poly] for n,poly in fam.items()}
for label,i,j in [('D',1,0),('E1',1,0),('E2',1,1),('E3',2,0),('E4',2,1)]:
    power_num=6*one/(5 if label=='D' else 7)
    shape[label]=[z**power_num for z in hexagon(i+j*mp.exp(I*mp.pi/3))]
assert set(shape)==set(disks)
lowest=[1,1,1]
nedge=0
for name,poly in shape.items():
    ix,iy,ox,oy,r=[D(v)/10**7 for v in disks[name]]
    gamma=D('1.2' if name[0]=='E' else '1.2884')
    for i,b in enumerate(poly):
        a=poly[i-1]
        ort=min(cr(b-a,c-a) for c in poly if c not in (a,b))
        h=cr(b-a,ix+I*iy-a)
        inc=h*h-abs(b-a)**2*r*r
        out=(gamma*r)**2-abs(ox+I*oy-b)**2
        nedge+=1
        assert min(ort,h,inc,out)>0
        lowest=list(map(min,lowest,[ort,inc,out]))
print('Checked independently by high-precision complex powers',len(shape),'faces',nedge,'edges')
for name,v in zip(['oriented','inner','outer'],lowest):print(name,mp.nstr(v,17))
tau=mp.findroot(lambda x:(1+x)/mp.sqrt(2)-(1+(x+1/x)**2)/4,D('.822'))
gam=(1+tau)/mp.sqrt(2)
print('threshold and finite cost',mp.nstr(tau,22),mp.nstr(gam,22))
tan=mp.tan(3*mp.pi/10)
# Independently solve the opening-angle and scale equations for
# rectangles, using the extensions prescribed in Section 3.
opening_tangent = mp.tan(3*mp.pi/20)
initial_r = tau**3/(1+tau*tau)
for j in range(101):
    t=tau+(1-tau)*j/100
    theta=2*mp.atan(t)
    s=1/mp.sin(theta)
    Y=mp.sqrt(gam**2-s*s)
    A=2*Y/s
    bl=A-t
    br=A-1/t
    lr=initial_r+(opening_tangent-initial_r)*j/100
    ll=mp.tan(3*mp.pi/10-mp.atan(lr))
    assert 0<lr<br+D('1e-50') and 0<ll<bl+D('1e-50')
    assert abs(mp.atan(ll)+mp.atan(lr)-3*mp.pi/10)<D('1e-60')
    assert -19*mp.pi/180<theta-2*mp.atan(ll)<mp.pi/2
    assert -mp.pi/2<theta-mp.pi+2*mp.atan(lr)<0
    if not j:print('scale ratio',mp.nstr((t+lr)/(1/t+ll),22))
print('Checked the two extension bounds at 101 angles')
T=D('.96')
alpha=2*mp.atan(T)
C=1/T
a=D('.11')
peak={'third':[],'left':[],'right':[],'angle1':[],'angle2':[],'angle3':[]}
def ray(x):return mp.exp(I*x)
def close(x,y):assert abs(x-y)<D('1e-48')
for j in range(101):
    t=tau+(1-tau)*j/100
    theta=2*mp.atan(t)
    k=t*t
    s=1/mp.sin(theta)
    Y=mp.sqrt(gam**2-s*s)
    lam=mp.findroot(lambda x:mp.atan(x)+mp.atan(x/k)-alpha/2,D('.38'))
    q=(t+lam)*ray(theta)
    phi=theta-2*mp.atan(lam/k)
    psi=theta+2*mp.atan(lam)
    x=(lam+a)/(C+(1-a)/(1+a))
    b=mp.findroot(lambda y:lam+y-x*(C+(k-y)/(k+y)),a)
    assert a*k-D('1e-50')<=b<=a+D('1e-50')
    zL=q+(lam+a)*ray(psi)
    zR=q+(lam+b)*ray(phi)
    core=q+x*(C+I)*ray(phi)
    left=-t+I
    right=t+I*k
    close(left-(q+lam*ray(psi)),I*ray(psi))
    close(right-(q+lam*ray(phi)),-I*k*ray(phi))
    close(core-(q+x*C*ray(phi)),I*x*ray(phi))
    close(core-(q+x*C*ray(psi)),-I*x*ray(psi))
    close(left-(zL+a*ray(psi+2*mp.atan(a))),I*ray(psi+2*mp.atan(a)))
    close(right-(zR+b*ray(phi-2*mp.atan(b/k))),-I*k*ray(phi-2*mp.atan(b/k)))
    close(mp.pi-alpha/2-mp.atan(lam)-mp.atan(lam/k),mp.pi-alpha)
    radius=(C+(1-a)/(1+a))/(2*mp.cos(alpha/2))*x
    center=q+radius*ray((phi+psi)/2)
    assert max([abs(z-center) for z in [q,zL,zR]]+[abs(core-center)+x])<=radius+D('1e-45')
    peak['third'].append(radius/x)
    peak['left'].append(max(abs(z+s-I*Y) for z in [q,zL]))
    peak['right'].append(max(abs(z/k-s-I*Y) for z in [q,zR]))
    peak['angle1'].append(mp.degrees(psi+2*mp.atan(a)))
    peak['angle2'].append(mp.degrees(phi-2*mp.atan(b/k)))
    peak['angle3'].append(mp.degrees(mp.pi-(psi-phi)-(2*mp.atan(a)+2*mp.atan(b/k))))
    if not j:
        print('Corner tangent angle',mp.nstr(peak['angle1'][-1],18))
        print('Corner enclosing distances',*[mp.nstr(abs(z+(1-I)*(1+t)/2),12) for z in [q,zL]])
for key,x in peak.items(): print(key,mp.nstr(min(x),12),mp.nstr(max(x),12))
