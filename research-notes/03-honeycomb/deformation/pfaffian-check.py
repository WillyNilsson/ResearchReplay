"""Numerical cross-check of (1). Requires numpy and scipy. No proof depends on these numbers."""
import numpy as np
from scipy.special import digamma
from scipy.linalg import lu_factor


def log_symbol(v):
    x = np.pi * np.abs(v) / 3
    t = np.sign(v) * (1j * np.pi/3)
    return (np.log1p(np.exp(-6*x)) + np.log1p(np.exp(-2*x-t))
            - np.log1p(np.exp(-8*x-t)))


def log_constant(sample_count=2**18, limit=1024.):
    v = np.linspace(-limit, limit, sample_count, endpoint=False)
    h = v[1]-v[0]
    f = log_symbol(v)
    density = -(f * digamma(.5+1j*v).real).sum() * (h / np.pi)
    fh = np.fft.fft(np.fft.ifftshift(f)) * (h / (2*np.pi))
    step = np.pi / limit
    k = np.arange(1, sample_count//2)
    quadratic = np.sum(k * fh[k] * fh[-k]) * step**2
    quadratic += step**2 * fh[0]**2 / 12  # first Euler--Maclaurin correction
    return density.real, quadratic.real


def check(limit, h, sizes):
    # Trapezoidal Fredholm determinant of 1 + P (S-1). Recur for the CD kernel.
    v = np.arange(-round(limit/h),round(limit/h)+1)*h
    a = np.zeros_like(v)
    b = 1/np.sqrt(np.cosh(np.pi*v))
    da = np.zeros_like(v)
    db = -0.5*np.pi*np.tanh(np.pi*v)*b
    j = np.sqrt(np.expm1(log_symbol(v)) * h)
    for m in range(1,max(sizes)+1):
        da,db = db,(2*b+2*v*db-(m-1)*da)/m
        a,b = b,(2*v*b-(m-1)*a)/m
        if m not in sizes:
            continue
        d = np.subtract.outer(v,v)
        np.fill_diagonal(d, 1)
        p = (np.outer(b,a)-np.outer(a,b))/d
        np.fill_diagonal(p,db*a-da*b)
        l,_ = lu_factor(np.eye(len(p))+p*np.outer(j,j)*(m/2))
        value = np.log(np.abs(l.diagonal())).sum()-(5/24)*np.log(2*m)
        yield m,value


if __name__ == '__main__':
    d,q = log_constant()
    print("density and quadratic terms", d,q)
    total = d+q
    print("target", total, "exponential", np.exp(total))
    for L, step in [(20,.075),(22,.05)]:
        print("limit, step",L,step)
        for n,val in check(L,step,[2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]):
            print(f"{n:5}   {val:.12f}   {val-total:+.6g}")
