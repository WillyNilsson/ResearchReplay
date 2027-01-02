"""Numerical cross-check using Jacobi theta functions. Requires mpmath."""
import mpmath as mp
mp.mp.dps = 60


def form(tau):
    q = mp.exp(mp.pi*1j*tau)

    def series(k):
        return sum(j**k*q**(2*j)/(1-q**(2*j)) for j in range(1, 70))

    eta = mp.pi**2/3*(1-24*series(1))
    G = 4*mp.pi**4/3*(1+240*series(3))

    def evaluate(t, s):
        z = t+s*tau
        a, b, c, d = [mp.jtheta(1, mp.pi*z, q, k)*mp.pi**k for k in range(4)]
        k = -b/a-2j*mp.pi*s
        P = (b/a)**2-c/a-eta
        Y = -(d/a-3*b*c/a**2+2*(b/a)**3)
        return G*k**2-12*P**2*k**2+6*P*Y*k-Y**2+2*Y*k**3

    return evaluate


j0 = -mp.mpf(19465109)/248832
t = mp.findroot(lambda y: mp.re(mp.kleinj(mp.mpc('0.5', y))*1728)-j0, (.94, 1.05))
tau = mp.mpc('.5', t)
f = form(tau)
print('tau =', tau)
print('j =', 1728*mp.kleinj(tau))
assert abs(1728*mp.kleinj(tau)-j0) < mp.mpf('1e-53')
for b in (0, 1, 2):
    for a in range(5) if b else [1, 2]:
        value = f(mp.mpf(a)/5, mp.mpf(b)/5)
        print(a, b, 'abs(F) =', mp.nstr(abs(value), 9))
        if (a, b) == (4, 2):
            assert abs(value) < mp.mpf('1e-52')
        else:
            assert abs(value) > mp.mpf('1e-3')
