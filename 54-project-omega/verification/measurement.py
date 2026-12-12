#!/usr/bin/env python3
"""Independent finite regression tests for measurement/flag leakage; requires numpy/scipy."""
from scipy.stats import beta
import numpy as np
from numpy.linalg import norm, eigvalsh, svd
from scipy.linalg import block_diag, expm
from json import dumps
if not __debug__: raise RuntimeError("Enable assertions")
R=np.random.default_rng(63001)
def G(n,m):return R.standard_normal((n,m))+1j*R.standard_normal((n,m))
def Q(n):return np.linalg.qr(G(n,n))[0]
def adj(x):return x.conj().T
def tn(x):return svd(x,compute_uv=False).sum()
def tr(x):return float(x.trace().real)
def bound(m):
    # Simultaneous one-sided Clopper-Pearson by a union bound, hypothetical only.
    a,b=[float(beta.ppf(.995,t+1,m-t)+1e-4) for t in (10_000,100)]
    assert a+b+2*np.sqrt(b)<1/8-1/128
    return {'hypothetical_only':True,'f_upper':a,'leak_upper':b,'sum_upper':a+b+2*np.sqrt(b)}
def measure(ranks,noise,g=7):
    d=sum(ranks);k=len(ranks)
    # Each nonorthogonal mixed program uses 2 columns. Start close to a direct-sum PVM.
    P=[];M=[];X0=G(g,2*g);X0/=norm(X0,axis=0)
    X=np.repeat(np.eye(g),2,axis=1)+noise*X0
    X/=norm(X,axis=0)*np.sqrt(2*g)
    Gram=np.kron(adj(X)@X,np.eye(d))
    Ext=np.kron(X,np.eye(d))
    for _ in range(g):
        A=Q(d);cuts=np.cumsum([0]+ranks)
        P.append([A[:,cuts[i]:cuts[i+1]]@adj(A[:,cuts[i]:cuts[i+1]]) for i in range(k)])
    shift=Q(d*g);shift=expm(noise*(shift-adj(shift)))
    failure=0;bad=0;compressed=np.zeros_like(Gram);H=[]
    for i in range(k):
        proj=block_diag(*[s[i] for s in P]);h=np.kron(np.eye(1),block_diag(*[s[i] for s in P for _ in range(2)]))
        H.append(h)
        F=(1-noise**2)*shift@proj@adj(shift)
        A=adj(Ext)@F@Ext
        failure+=tr(A)
        bad+=tr((np.eye(d*2*g)-h)@A)
        compressed+=h@A@h
    assert min(eigvalsh(compressed))>-1e-10
    u=d-failure+2*np.sqrt(max(0,d*bad))
    assert tn(Gram-compressed)<=u+1e-8
    for H0 in H:assert tn(H0@Gram-Gram@H0)<=2*u+1e-8
    return float(tn(Gram-compressed)/max(1e-8,u))
def phaseproof(M,N,noise):
    # A mixed ensemble with a common rescaled partial shift plus an arbitrary error isometry.
    z=np.exp(2j*np.pi*np.arange(M)/M)
    x=z[None,:]**np.arange(N)[:,None]/np.sqrt(N)
    x=np.repeat(x,2,axis=1)+noise*G(N,2*M);x/=norm(x,axis=0)*np.sqrt(2*M)
    C=np.eye(N)[:-1,:];D=np.eye(N)[1:,:]
    R0=Q(2*N)[:N-1,:N];R1=Q(2*N)[:N-1,:N]
    C=(1-noise)*C+noise*R0;D=(1-noise)*D+noise*R1
    s=C@x;t=D@x*np.conj(z.repeat(2))
    p=(norm(s)**2+norm(t)**2)/2;ell=norm(s-t)**2/4
    gap=1-p+ell+2*np.sqrt(ell)-(1/N-1/M)
    assert gap>=-1e-10
    return float(gap)
res=[measure(rank,j) for rank in [[1,1],[1,1,1],[2,1],[2,2],[1,2,1],[2,0,1],[2,1,2]]
     for j in [1e-4,.001,.01,.1,.5,.75] for _ in range(3)]
gap=[phaseproof(m,n,j) for m in [17,32,63] for n in range(1,13) for j in (0,.001,.03,.2,.4)]
print(dumps({'measurement_trials':len(res),'max_residual_to_bound':round(max(res),7),
             'mixed_phase_trials':len(gap),'min_phase_slack':round(min(gap),7),
             'statistics':bound(250000)},sort_keys=True,indent=2))

