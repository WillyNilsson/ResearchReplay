"""Exact symbolic checks for the confluent Heun note. Requires SymPy."""
import sympy as sp


def zero(expr):
    result = sp.cancel(expr)
    assert result == 0, sp.factor(result)


def conic():
    x, y, d, A, B, u = sp.symbols("x y d A B u")
    for chi in (0, 1):
        G = chi+A*y-y*y
        total = B-d*A-(x-2*d)*y
        product = (d*x-d*d-1)*G
        offset = (B+d*A)/y+2*d*chi/y**2
        F = (1-A/y-chi/y**2)*(1-d*B/y-chi*d*d/y**2)
        zero(-(total+2*d*G/y)/y+offset-x)
        zero((product+d*G*total/y+(d*G/y)**2)/y**2-F)
        for eps in (1, -1):
            L = (eps*d-1)*(A-eps*B)
            M = -chi*(d-eps)**2-(B-d*A)**2/4
            zero(F-(1-eps*offset/2)**2-L/y-M/y**2)
    print("Both conics and the two cancellation identities pass.")


def phases():
    # w_j is exp(pi*i*r_j). Impose gamma_j=0 using w_j=i^(N+1).
    # All checks are Laurent polynomial identities in the other w_j.
    w, I = sp.symbols("w0:3"), sp.I
    cases = 0
    for N in range(4):
        eps = (-1)**N
        gamma = [(z/I**N+I**N/z)/2 for z in w]
        for family, k in (("I", 3), ("I", 2), ("II", 2), ("II", 1), ("II", 0)):
            if family == "I":
                a, b = w[:2]
                chi = 1
                A = -I*(a*b+1/(a*b))
                B = I*(a/b+b/a)
                d = -w[2]**2 if k == 3 else sp.S.Zero
                Y = I*w[2]*I**N if k == 3 else I*eps
            else:
                chi = 0
                A = sp.S.One
                B = -w[1]**2 if k == 2 else sp.S.Zero
                d = -w[0]**2 if k >= 1 else sp.S.Zero
                Y = [-sp.S.One, -eps*w[0]*I**N, -eps*w[0]*w[1]][k]
            L = (eps*d-1)*(A-eps*B)
            M = -chi*(d-eps)**2-(B-d*A)**2/4
            zero(L/Y-2**k*sp.prod(gamma[:k]))
            cases += 1
            for mask in range(1, 1 << k):
                fixed = {w[j]: I**(N+1) for j in range(k) if mask & (1 << j)}
                target = 0
                if len(fixed) == 1:
                    target = (sp.Integer(2)**(k-2)*sp.prod(
                        gamma[j] for j in range(k) if w[j] not in fixed))**2
                zero((M/Y**2).subs(fixed)-target)
                cases += 1
    print("Phase identities pass in", cases, "symbolic cases.")


def gauges():
    z, t, u, m, n, h = sp.symbols("z t u m n h")
    c0 = ((m-n)**2-1)/4
    ct = ((m+n+1)**2-1)/4
    for d in (0, 1):
        P = d+1/z-t*(m+n)/(z*(z-t))
        Q = -(d*h+1-d)/z-t*m*n/(z*z*(z-t))+u/(z*(z-t))
        E = u+c0+ct+sp.Rational(1, 4)+d*t*(m+n)/2
        tail = d*(sp.Rational(1, 4)+(h+sp.Rational(1, 2))/z)+(1-d)/z
        V = c0/z**2+ct/(z-t)**2-E/(z*(z-t))+tail
        zero(P.diff(z)/2+P*P/4-Q-V)
    p, q, i, j, s = sp.symbols("p q i j s")
    T0 = i*p+j*q
    T1 = (-j-1)*p+(-i-1)*q
    shift = u+s*(T0-T1)/(1-s)
    zero(-s*T0+(s-1)*u-(-s*T1+(s-1)*shift))
    zero(i+p-j-q-((-j-1)+p-(-i-1)-q))
    print("Both mass gauges and the diagonal swap pass.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are active.")
    conic()
    phases()
    gauges()
