"""Rigorous interval evaluation of two link-dynamics asymptotic profiles.

Requires python-flint. See the accompanying manuscript for the analytic
justification of the spectral expansion, truncation and quadrature bounds.
Run with no arguments to check all four signs and both maximal values.
"""
from functools import lru_cache
from flint import arb as R, arb_mat, ctx
ctx.prec = 176
ZERO, ONE, PI = R(0), R(1), R.pi()
START = 11
TOL = ONE / 10**13


def require(cond):
    if not cond:
        raise ArithmeticError("verification failed")


def coeff(x, j):
    return 4*R(j+1).sqrt()*(-9*x*(R(j)-ONE/2)**2).exp()


def tail(x, k):
    # For j >= k+1 the ratio of successive majorants is less than
    # 2 exp(-18 x (k+1)).
    r = 2*(-18*x*(k+1)).exp()
    require(r < 1)
    return coeff(x, k+1)/(1-r)


def majorant(x):
    k = 10
    while not 2*(-18*x*(k+1)).exp() < ONE/2:
        k *= 2
    z = R(5)
    for j in range(1, k+1):
        z *= 1 + coeff(x,j)
    return z * tail(x,k).exp()


@lru_cache(None)
def panel(ex):
    a = R(2)**ex
    bound = majorant(a)
    k = 1
    while not 2*(-18*a*(k+1)).exp() < ONE/2:
        k += 1
    while not bound * tail(a, k) < TOL:
        k += 1
    q = 1
    cauchy = 4*a*(majorant(a/2)+1)
    while not cauchy * R(2)**(-2*q) < TOL:
        q += 1
    nodes = []
    for i in range(q):
        z,w = R.legendre_p_root(q,i,weight=True)
        nodes.append((a*(3+z)/2, a*w/2))
    return k, nodes


def root(r, j):
    # Bracket the unique zero by monotonicity.
    t = PI*j
    lo, hi = t-PI/2, t
    def fun(z):
        return z + (r*z).atan()-t
    require(fun(lo)<0 and fun(hi)>0)
    for _ in range(130):
        z = (lo+hi)/2
        b = fun(z)
        if b>0:
            hi = z
        elif b<0:
            lo = z
        else:
            break
    require(fun(lo)<0 and fun(hi)>0)
    return lo.union(hi)


def basis(r, k):
    require(r>1 and r<2)
    w = [ZERO]+[root(r,j) for j in range(1,k+1)]
    h = [z*z for z in w]
    A = [[ZERO]*(k+1) for _ in range(k+1)]
    J = [[ZERO]*(k+1) for _ in range(k+1)]
    co = [[ZERO]*(k+1) for _ in range(k+1)]
    s = [z.sin() for z in w]
    c = [z.cos() for z in w]
    norm, m, d, left, right = [[ZERO] for _ in range(5)]
    for j in range(1,k+1):
        z = w[j]
        b = (ONE/2 - s[j]*c[j]/(2*z)).sqrt()
        norm.append(b)
        m.append((1-c[j])/(z*b))
        d.append(-m[j]+2*(s[j]-z*c[j])/(h[j]*b*(1+r)))
        left.append(-c[j]/b)
        right.append(-1/b)
        J[j][0] = m[j]
        J[0][j] = -J[j][0]
        A[j][0] = (2*r*s[j]/b+4*m[j])/(1+r)
        A[0][j] = -A[j][0]
        co[0][j] = (right[j]-left[j])*(-2*m[j]-r*s[j]/b)/((1+r)*z)
    for j in range(2,k+1):
        for i in range(1,j):
            # T = integral u_i(x) cos(w_j(1-x)) / norm_j dx
            plus = (1-c[i]*c[j]+s[i]*s[j])/(w[i]+w[j])
            minus = (1-c[i]*c[j]-s[i]*s[j])/(w[i]-w[j])
            t = (plus+minus)/(2*norm[i]*norm[j])
            u = (plus-minus)/(2*norm[i]*norm[j])
            J[i][j] = 2*(m[i]/norm[j]-t)/w[j]-m[i]*m[j]-d[i]*m[j]+m[i]*d[j]
            J[j][i] = -J[i][j]
            A[i][j] = -w[j]*t+w[i]*u
            A[j][i] = -A[i][j]
            co[i][j] = (left[i]*right[j]-left[j]*right[i])*A[i][j]/(w[i]*w[j])
    return h,A,J,co


def integral(u, binary):
    # u is reciprocal endpoint mass.
    h,A,J,co = basis(1/u, max(panel(i)[0] for i in range(-START,4)))
    require(majorant(R(16))-5 < TOL)
    val = ZERO
    for ex in range(-START,4):
        k, nodes = panel(ex)
        n = k+1
        if binary:
            JJ = arb_mat([row[:n] for row in J[:n]])
        def sample(t):
            d = [(-z*t).exp() for z in h[:n]]
            if binary:
                DAD = arb_mat([[A[i][j]*d[i]*d[j]/4 for j in range(n)]
                               for i in range(n)])
                mat = JJ*DAD
                for i in range(n):
                    mat[i,i] += 1
                value = 1-mat.det().nonnegative_part().sqrt()
            else:
                value = sum(co[i][j]*d[i]*d[j] for j in range(1,n) for i in range(j))
            return value + R(0,TOL)
        if ex == -START:
            a = R(2)**ex
            val += a*ONE.union(sample(a))
        val += sum(weight*sample(t) for t,weight in nodes) + R(0,TOL)
    return val + R(0,TOL)


def evaluate(j, binary, lower):
    x = R(j)/10000
    u = 1/x-1
    step = R(4)/10000
    v = integral(u,binary)
    w = integral(u+step if lower else u-step,binary)
    secant = u*((v-w) if lower else (w-v)) - step*(4*x-2)*v
    print('binary' if binary else 'distinct','x',j,'/10000','value',v,'neighbor',w,
          'signed test',secant,flush=True)
    bound = R(2 if binary or lower else 1) / 10**8
    require(secant > bound if lower else secant < -bound)
    return v


def bracket(x, y, binary, lower, upper):
    a,b = R(x)/10000,R(y)/10000
    v,w = evaluate(x,binary,True), evaluate(y,binary,False)
    require(a**2*(1-a)**2*v > lower)
    # Convexity in u bounds the profile on [a,b] by a quartic
    # z(1-z)^2 times the affine interpolant of av and bw.
    # The Bernstein coefficient of order j for a product of four
    # affine factors is the average with j factors at the right endpoint.
    from itertools import combinations
    from math import prod, comb
    factors = [(a,b),(1-a,1-b),(1-a,1-b),(a*v,b*w)]
    for j in range(5):
        val = sum(prod(pair[int(i in S)] for i,pair in enumerate(factors))
                  for S in combinations(range(4),j))/comb(4,j)
        print('coefficient',j,val.lower(),val.upper(),flush=True)
        require(val<upper)
    print('maximum enclosed by',lower,upper,flush=True)


if __name__ == '__main__':
    bracket(5604,5606,True,R('0.01150485'),R('0.01150487'))
    bracket(5652,5653,False,R('0.02058096'),R('0.02058099'))
    print('All strict tests passed.')
