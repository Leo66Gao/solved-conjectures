#!/usr/bin/env python3
"""Independent floating-point attempts at falsification; not a proof.
Requires numpy. Run OPENBLAS_NUM_THREADS=1 python3 stress.py.
All seeds are fixed. Output rounded for readability; BLAS results may vary.
"""
import numpy as np
from itertools import product, permutations
from math import comb
from collections import defaultdict
from json import dumps
from numpy.linalg import norm, eigvalsh, eigh, qr, svd
R=np.random.default_rng(20261212)
if not __debug__:raise RuntimeError("Enable assertions")
def G(*shape):return R.standard_normal(shape)+1j*R.standard_normal(shape)
def unit(n):return qr(G(n,n))[0]
def col(x):return x/norm(x)
def adj(x):return x.conj().T
def sq(x):return float(np.vdot(x,x).real)
def trace(x):return float(x.trace().real)
def psqrt(x):
    u,v=eigh(x); assert min(u)>-1e-8
    return (v*np.sqrt(np.maximum(0,u)))@adj(v)
def tn(x):return float(svd(x,compute_uv=False).sum())
def gram(x):return adj(x)@x
def tp(a,n):
    v=np.ones((1,1))
    for _ in range(n):v=np.kron(v,a)
    return v
def S(n,d):return comb(n+d*d-1,n)
stats=defaultdict(list)
def tally(k,v):stats[k].append(float(v))
def ports(d,n):
    # Independent recursive construction of W, using no permutation expansion.
    W=np.array([[1.]])
    for m in range(1,n+1):
        H=np.kron(W,np.eye(d))
        W=d*H
        for j in range(m-1):
            W=W+H.reshape((d,)*m+(-1,)).swapaxes(j,m-1).reshape(H.shape)
    return W/trace(W)
def pbt(d,n):
    D=psqrt(ports(d,n));D0=psqrt(ports(d,n-1));p=n/(n+d*d-1)
    K=[]
    for i in range(n):
        J=np.zeros((d**(n+1),d**(n-1)))
        for j,x in enumerate(product(range(d),repeat=n-1)):
            for a in range(d):
                y=(a,)+x[:i]+(a,)+x[i:]
                J[np.ravel_multi_index(y,(d,)*(n+1)),j]=1
        K.append(np.sqrt(p/n)*D0@J.T@np.kron(np.eye(d),np.linalg.inv(D)))
    B=np.vstack(K)
    assert np.isclose(norm(B,2),1)
    tally('port-norm',abs(norm(B,2)-1))
    # Arbitrary input entangled with reference; arbitrary pure Stinespring of noisy channel.
    for noisy in (False,True):
        b=d*(1+int(noisy))
        T=unit(b)[:,:d];V=tp(T,n)
        psi=col(G(d,3)); phi=(D@V.T).reshape((d**n,)+(b,)*n)
        for i,k in enumerate(K):
            inp=np.einsum('cr,az->carz',psi,phi.reshape(d**n,-1)).reshape(d**(n+1),-1)
            out=(k@inp).reshape((d**(n-1),3)+(b,)*n)
            out=np.moveaxis(out,i+2,1).reshape(d**(n-1),b,3,-1)
            rest=D0@tp(T,n-1).T
            ideal=np.sqrt(p/n)*np.einsum('az,br->abrz',rest,T@psi)
            tally('port-residue',norm(out-ideal));assert norm(out-ideal)<1e-9

def phase(N,k,M):
    z=np.exp(2j*np.pi*np.arange(M)/M);D=np.diag(z)
    T=(z[:,None]**np.arange(M))/np.sqrt(M)
    # D shifts Fourier mode j to j+1
    T=(T*(np.roll(np.arange(M),1)/M))@adj(T)
    B0=np.diag(0.5+R.random(N))+G(N,N)/np.sqrt(N)
    B0=B0*norm(np.linalg.inv(B0),2)
    s=B0@(z[None,:]**np.arange(N)[:,None])
    w=norm(s,axis=0); X=s/(w*np.sqrt(M))
    Y=z[None,:]**np.arange(N-k)[:,None]/(w*np.sqrt(M))
    P=gram(X);A=gram(Y); p=np.real(np.diag(A))*M
    for j in range(k+1):
        Rj=np.diag(z**j)
        assert np.min(eigvalsh(Rj@P@adj(Rj)-A))>-1e-9
    B=A/np.sqrt(p[:,None]*p[None,:])
    E=M*B*T
    assert min(eigvalsh(E))>-1e-9 and max(eigvalsh(E))<=1+1e-9
    assert norm(E-adj(D)@E@D-B+np.eye(M)/M)<1e-9
    l=np.sqrt(p)/(1-p+k/M);PL=l[:,None]*P*l[None,:]
    Z=np.diag(z**k)
    lhs=trace(E@(PL-Z@PL@adj(Z)))
    low=k*np.mean(l*np.sqrt(p))**2/(N-k)-k*np.mean(l*l)/M
    high=np.mean(l*l*(1-p))
    assert low<=lhs+1e-8 and lhs<=high+1e-8
    tally('phase-ratio',np.mean(p/(1-p+k/M))*k/(N-k))
    tally('phase-sawtooth',norm(E-adj(D)@E@D-B+np.eye(M)/M))
def sine(N):
    shift=np.eye(N,k=1)
    for z in np.exp(2j*np.pi*R.random(10)):
        x=np.sqrt(2/(N+1))*np.sin(np.pi*(np.arange(N)+1)/(N+1))*z**np.arange(N)
        a=np.real(z.conjugate()*np.vdot(x,shift@x))
        t=0.5*(1-a)
        assert np.isclose(t,np.sin(np.pi/(2*N+2))**2)
        tally('phase-sine',abs(t-np.sin(np.pi/(2*N+2))**2))
def cochain(d,g,r,m):
    # Nonorthogonal, mixed codewords. Arbitrary success contractions are intentionally bad.
    n=d*d+1;h=d+3
    x=G(n,g*r);x/=norm(x,axis=0)*np.sqrt(g*r)
    U=np.array([unit(d) for _ in range(g)]).repeat(r,0)
    v=G(h*d,n*d);v/=norm(v,2)
    L=v@np.kron(x,np.eye(d))
    B=L.reshape(h,d,g*r,d)
    y=np.einsum('aigj,gij->ag',B,U.conj())/d
    W=np.einsum('gij,gh->gihj',U,np.eye(g*r)).reshape(g*r*d,g*r*d)
    p=sq(L)/d;ell=p-sq(y);z=1-p+2*np.sqrt(max(0,ell))
    P=gram(x);A=gram(y)
    assert tn(W@np.kron(P,np.eye(d))-np.kron(A,np.eye(d))@W)<=d*z+1e-9
    for _ in range(m):
        a,b,c,e=R.integers(0,d,size=4)
        w=U[:,a,b].conj()*U[:,c,e];f=R.normal()
        H=np.diag(np.exp(1j*f*w.real))
        assert tn(H@P@adj(H)-P)<=2*abs(f)*d*z+1e-9
    mask=(np.arange(g*r)//r)[:,None]==(np.arange(g*r)//r)[None,:]
    err=sq(psqrt(P)*(~mask));cap=tn(P-P*mask)
    assert err<=cap+1e-8 and 1-err<=n/g+1e-8
    tally('polar-error-over-bound',err/cap)
def recycle(d,p,noise,m):
    a=3;d0=a*d
    U=unit(d);x=col(G(a));y=col(G(a))
    X=np.kron(x[:,None],np.eye(d));Y=np.kron(y[:,None],np.eye(d))
    V=np.sqrt(p)*Y@U@adj(X)+(np.eye(d0)-Y@adj(Y))@unit(d0)@(np.eye(d0)-X@adj(X))
    V=(1-noise)*V+noise*unit(d0)
    scale=np.vdot(Y@U,V@X)/d;Y*=scale/abs(scale);scale=abs(scale)
    err=norm(V@X-scale*Y@U,2)
    delta=1-min(eigvalsh(gram(V@X)))
    phi=col(G(d,2));a0=X@phi;loss=0
    for j in range(1,m+1):
        f=V@a0;loss+=sq(a0)-sq(f)
        q=unit(2*d)
        phi=(q@(U@phi).ravel()).reshape(d,2)
        step=(f.reshape(3,2*d)@q.T).reshape(d0,2)
        a0=adj(V)@step;phi=adj(U)@phi
        c=np.vdot(X@phi,a0)
        bound=np.sqrt(max(0,j*delta*(1-sq(a0))))+2*j*err
        assert abs(1-c)<=bound+1e-8 and loss<=1-sq(a0)+1e-9
        if not noise:assert c.real>=(1-j*delta)/(1+j*delta)-1e-8
        tally('recycle-error-over-bound',abs(1-c)/max(1e-12,bound))
def local(d,n):
    # Orthogonal Weyl basis, exact local correction.
    z=np.exp(2j*np.pi/d)
    W=np.stack([np.roll(np.eye(d),j,axis=0)@np.diag(z**(k*np.arange(d)))
                for j,k in product(range(d),repeat=2)])
    for h in np.geomspace(1e-6,.05,n):
        A=unit(d);U=(A*np.exp(1j*h*(2*R.random(d)-1)))@adj(A)
        coeff=np.einsum('aij,ij->a',W.conj(),U)/d
        r=np.sqrt(np.array([1-h]+[h/(d*d-1)]*(d*d-1)))
        K=np.hstack(r[:,None,None]*W)
        x=col(coeff/r);p=sq(K@np.kron(x[:,None],np.eye(d)))/d
        E=K@np.kron(x[:,None],np.eye(d))-np.sqrt(p)*U
        assert norm(E)<1e-9 and 1-p<=(d*d+1)*h+1e-9
        assert norm(K@adj(K)-np.eye(d))<1e-9
        tally('correction-residue',norm(E))
if __name__=='__main__':
    for d,upto in [(2,5),(3,3),(4,2)]:
        for i in range(1,upto+1):pbt(d,i)
    for N in range(2,15):
        for k in range(1,N):phase(N,k,2*N+3)
        sine(N)
    for d in (2,3,4,5):
        for p in (0.5,0.9,0.99,0.99999):
            for noise in (0,.01,.1):recycle(d,p,noise,150)
        for r in (1,2,3):cochain(d,11,r,30)
        local(d,40)
    print(dumps({k:{'n':len(v),'max':float(f'{max(v):.7g}')} for k,v in sorted(stats.items())},indent=2))

