"""Numerical cross-check of the absorbing one-site formula and its integral."""
import numpy as np
from scipy.linalg import expm
def flux(L,start=0,last=np.inf,time=None):
    k=np.arange(0,L,2)[:,None]
    l=np.arange(1,L,2)[None,:]
    x,y=np.pi*k/(2*L),np.pi*l/(2*L)
    den=2*(np.sin(x)**2+np.sin(y)**2)
    a=8/L**2*(1+(k>0).astype(int))*(np.cos(x)*np.cos(y))**2
    if time is not None:return np.sum(a*np.exp(-den*time))
    return np.sum(a*(np.exp(-den*start)-np.exp(-den*last))/(2*den))
def direct(L,t):
    Q=np.diag(np.full(L-1,.5),1)+np.diag(np.full(L-1,.5),-1)
    Q-=np.diag(Q.sum(1))
    P=expm(t*Q)
    j=np.arange(L)
    return (P@np.sign(j[None,:]-j[:,None])@P)[0,1]
if __name__=='__main__':
    errors=[]
    for L in range(2,31):
        for t in (0.,.01,.5,1.,L/2,L,2*L,L*L/10,L*L):
            errors.append(abs(flux(L,time=t)-direct(L,t)))
    print('independent transition matrix tests',len(errors),'maximum error',max(errors))
    assert max(errors)<2e-13
    print('L    integrated total    L times next difference    late arrivals/log L')
    for L in (8,16,32,64,128,256,512,1024,2048):
        f=flux(L);delta=flux(L+1)-f
        print('%4d %16.10f %24.10f %21.10f'%(L,f,L*delta,flux(L,start=3*L)/np.log(L)))
