"""Small exact checks of lattice identities. No cohomological assertions are tested."""
from random import Random
from sympy import Matrix, Poly, Rational, eye, zeros, diag, ilcm, ZZ
from sympy.matrices.normalforms import smith_normal_form
from fractions import Fraction


def valuation(x, p):
    def v(m):
        assert m
        out = 0
        while m % p == 0:
            m //= p
            out += 1
        return out
    a, b = Fraction(x).as_integer_ratio()
    return v(a)-v(b)


def lattice_dist(A, p):
    # Length of (L+A L)/L via rational Smith exponents.
    mult = ilcm(*[int(x.q) for x in A])
    smith = smith_normal_form(A*mult, domain=ZZ)
    return sum(max(0, valuation(mult,p) - valuation(x,p)) for x in smith.diagonal())


def check(B,A,spinor,case):
    n = B.rows
    I = eye(n)
    assert A.T * B * A == B
    delta = (1-int(A.det())) // 2
    R = I-A
    U = R.columnspace()
    if U:
        X = Matrix.hstack(*U)
        lifts = I[:,list(R.rref()[1])]
        assert R*lifts == X
        wall = X.T*B*lifts
        assert wall + wall.T == X.T*B*X
        wall_disc = 2**len(U)*wall.det()
    else:
        wall_disc = 1
    assert (len(U)-delta)%2 == 0
    Y = ((I+A)**n).nullspace()
    u = len(Y)
    disc_neg = 1
    if u:
        M = Matrix.hstack(*Y)
        disc_neg = (M.T*B*M).det()
        assert disc_neg
    char = A.charpoly().as_poly()
    t = char.gens[0]
    f = char.exquo(Poly((t+1)**u,t)).eval(-1)
    assert f
    for p in (2,3,5,7,11,13):
        d = lattice_dist(A,p)
        assert valuation(wall_disc/spinor,p)%2==0,case
        assert (valuation(spinor,p) - (p==2)*delta - d)%2 == 0,case
        assert (valuation(disc_neg,p) - (p==2)*n - d - valuation(f,p))%2==0,case
        for k in (2,3):
            assert (lattice_dist(A**k,p)-k*d)%2==0,case
    return (u, n-R.rank(),int(u>0 and len((I+A).nullspace())<u))


def run():
    rng = Random(7789)
    tests = []
    hyper = Matrix([[0,1],[1,0]])
    for n in (3,4,5,6):
        for style in (0,1,2):
            B = diag(*([1 if (style==0 or i%2==0) else -1 for i in range(n)]))
            w = Matrix([1]*n)
            if style==2:
                B = diag(*([hyper]*(n//2)+([1] if n%2 else [])))
                w = Matrix([0]*(n-n%2)+([1] if n%2 else []))
            A = eye(n)
            spinor = Rational(1)
            for i in range(10):
                tests.append(check(B,A,spinor,(n,style,i)))
                while True:
                    x = Matrix([rng.randrange(-5,6) for _ in range(n)])
                    if any(w):
                        x[-1] = 0
                        x[-1] = -(w.T*B*x)[0]/B[-1,-1]
                    norm = (x.T*B*x)[0]
                    if norm: break
                assert (w.T*B*x)[0]==0
                A = (eye(n)-2*x*x.T*B/norm)*A
                spinor *= norm
                assert A*w==w
    B = diag(hyper,hyper)
    a = Matrix([1,0,0,0])
    for u in (1,2,4,6,12):
        v = Matrix([0,0,Rational(1,u),Rational(1,u)])
        N = v*a.T*B - a*v.T*B
        assert N**3 == zeros(4) and N**2 != zeros(4)
        A = eye(4) + N + N**2/2
        for sign in (-1,1):
            tests.append(check(B,sign*A,1,("nilpotent",sign,u)))
    counter = Matrix([[0,1],[-1,0]])
    assert valuation((eye(2)+counter).det(),2)==1
    assert lattice_dist(counter,2)==0
    print(len(tests),'isometries,',sum(bool(x[0]) for x in tests),'with negative root,',sum(x[2] for x in tests),'nonsemisimple there')
    print(6*len(tests),'local tests, including',12*len(tests),'power distance identities and one control failure without a fixed characteristic lift')

if __name__=="__main__":
    run()
