"""Numerical checks for coalescing particles killed at either endpoint.

Compare the full subset generator with the Pfaffian joint occupation,
the cosine determinant and the two-walker survival formula. Independently
integrate the continuum determinant and evaluate the exit-time series.
The numerical checks are separate from all proofs.
"""
import itertools
from math import cosh, pi
import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply


def population(L):
    n = 1 << (L-1)
    dest, src, rates = [], [], []
    for state in range(1, n):
        for i in range(L-1):
            bit = 1 << i
            if state & bit:
                for nxt in (bit >> 1, (bit << 1) & (n-1)):
                    dest.extend(((state ^ bit) | nxt, state))
                    src.extend((state, state))
                    rates.extend((.5, -.5))
    return coo_matrix((rates, (dest, src)), shape=(n,n)).tocsc()


def reflecting(L, t):
    mat = np.diag(np.full(L-1,.5),1)
    mat = mat + mat.T
    mat -= np.diag(mat.sum(axis=1))
    P = expm(t * mat)
    j = np.arange(L)
    return P @ np.sign(j[None,:] - j[:,None]) @ P


def pfaffian(mat):
    if not mat.size:
        return 1.
    n = len(mat)
    return sum((-1)**(j+1) * mat[0,j] * pfaffian(
        np.delete(np.delete(mat,[0,j],axis=0),[0,j],axis=1))
        for j in range(1,n))


def joint(sites, U):
    x = [j for i in sites for j in (i, i+1)]
    skew = U[np.ix_(x,x)]
    ind = np.arange(len(x))
    skew -= np.sign(ind[None,:] - ind[:,None])
    skew[0::2,1::2] += np.eye(len(sites))
    skew[1::2,0::2] -= np.eye(len(sites))
    return pfaffian(skew)


def finite_W(L,t):
    e, o = np.arange(0,L,2), np.arange(1,L,2)
    x = (np.arange(L)[:,None]+.5) * (np.pi/L)
    q = np.cos(x * e) * np.sqrt((1+(e!=0).astype(float))/L)
    r = np.sin(x * o) * np.sqrt(2./L)
    rate = 1-np.cos(np.pi*np.arange(L)/L)
    B = (q.T@r) * np.cos(o*np.pi/(2*L))
    B *= np.exp(-.5*t*(rate[e,None]+rate[o]))
    return np.linalg.det(np.eye(len(e))-B@B.T)


def continuum_reward(s):
    if s <= 0:
        return .5
    k = max(3, int(4./np.sqrt(s))+1)
    i = np.arange(0,k,2.)[:,None]
    j = np.arange(1,k,2.)[None,:]
    inner = np.sqrt(2*(2-(i==0))) * 2*j/(np.pi*(j*j-i*i))
    B = inner * np.exp(-np.pi**2/4*(i*i+j*j)*s)
    return .5*(1.-np.linalg.det(np.eye(len(i))-B@B.T))


def checks():
    errors = []
    count = 0
    for L in range(2,10):
        Q = population(L)
        initial = np.zeros(Q.shape[0])
        initial[-1] = 1.
        labels = np.arange(len(initial))
        weight = np.array([.5**j.bit_count() for j in range(len(initial))])
        for t in (0., .05, .6, 1.4, .1*L*L, .7*L*L):
            pop = expm_multiply(t*Q, initial)
            U = reflecting(L,t)
            errors += [abs(pop.sum()-1.), abs(1.-pop[0]-U[0,-1]),
                       abs(pop@weight-finite_W(L,t))]
            for r in range(1,4):
                for sites in itertools.combinations(range(L-1),r):
                    target = sum(1<<j for j in sites)
                    prob = sum(pop[(labels & target) == target])
                    errors.append(abs(prob-joint(sites,U)))
                    count += 1
    print('48 times and lengths,', count, 'joint probabilities')
    print('max absolute error among all checks %.3g' % max(errors))
    assert max(errors) < 1e-11
    # Numerical cutoff errors are separate from the reported quadrature error.
    # Near zero the determinant is very small, so use a separate short panel.
    a,b = quad(continuum_reward,.0001,8.,points=[.001,.01,.1,1.],
               epsabs=1e-13,epsrel=1e-13)
    print('estimated binary H %.12f (quadrature estimate %.2g)' % (a+.00005,b))
    h0 = .5-16/pi**3*sum((-1)**j/((2*j+1)**3*cosh((2*j+1)*pi/2))
                          for j in range(15))
    print('H0 %.12f, threshold %.12f' % (h0,8*pi*h0/3))


if __name__ == '__main__':
    checks()
