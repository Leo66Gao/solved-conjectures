#!/usr/bin/env python3
"""Exact scalar, polynomial, and example checks for the four-forms theorem.

Requires Python >=3.9 only. The proof in Four-forms.tex does not rely on code.
Never use Python's -O flag: the checks deliberately use assert.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from math import comb, factorial
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run without -O")

a, g, b, l = map(Q, ("1.714","1.092",".82",".22"))
e=1-b
for d,t in ((2,1+a),(3,1+g),(4,1+b)):
    assert (t**(3*(d-1)) < comb(3*d,3))
    print("base",d,t**(3*(d-1)),"<",comb(3*d,3))
    for k in range(1,80):
        q = Q(d**d,(d-1)**(d-1))
        for j in range(1,d):
            q *= (k+Q(j,d))/(k+Q(j,d-1))
        assert q == Q(comb((k+1)*d,k+1),comb(d*k,k))
c=a-1-(a*g-1)**2/((1+a)*g*g)
assert c > g-1 and 2*(g-1)+c > 3*l
assert l*b > e
D=(2+l)*b*b*(9+3*b)-18*e
gain=(2*l*e-24*e*e/D)/4
assert D>0 and gain>Q(1,200)
print("third-order coefficient",c,"fourth-order guaranteed gain",gain)

# Independent symbolic enumeration. Variables for both directions of all twelve
# ordered edges are unrelated. b and l are also indeterminates here.
class P(dict):
    def __init__(self,x=0):
        if isinstance(x,str): super().__init__({(x,):1})
        elif isinstance(x,dict): super().__init__({k:v for k,v in x.items() if v})
        else: super().__init__({():x} if x else {})
    def __add__(self,o):
        t=defaultdict(int,self)
        for k,v in P(o).items(): t[k]+=v
        return P(t)
    __radd__=__add__
    def __neg__(self): return P({k:-v for k,v in self.items()})
    def __sub__(self,o): return self + (-o)
    def __rsub__(self,o): return o + (-self)
    def __mul__(self,o):
        t=defaultdict(int)
        for m,v in self.items():
            for n,w in P(o).items(): t[tuple(sorted(m+n))]+=v*w
        return P(t)
    __rmul__=__mul__
    def __pow__(self,r):
        assert r>=0
        z=P(1)
        for _ in range(r): z=z*self
        return z

def mul(xs):
    ans=1
    for x in xs: ans*=x
    return ans

def per(A,I):
    return sum(mul(A[i,j] for i,j in zip(I,J)) for J in permutations(I))
def pair(A,I):
    return sum(A[j,k]*A[k,j]*mul(A[t,t] for t in I if t not in (j,k))
               for j,k in combinations(I,2))

I=tuple(range(4))
A={(i,j):P(1 if i==j else f"a{i}{j}") for i,j in product(I,repeat=2)}
T,L=P("b"),P("l")
X={(i,j):A[i,j]*A[j,i] for i,j in product(I,repeat=2)}
u=sum(X[i,j] for i,j in combinations(I,2))
v=sum(A[i,j]*A[j,k]*A[k,i] for i,j,k in permutations(I,3) if i<min(j,k))
w=sum(X[0,j]*X[k,r] for j,k,r in permutations(I[1:]) if k<r)
z=sum(A[0,j]*A[j,k]*A[k,r]*A[r,0] for j,k,r in permutations(I[1:]))
assert per(A,I)==1+u+v+w+z
p=h=m=bp=bl=0
for i in I:
    J=tuple(j for j in I if j!=i)
    B={(j,k):A[j,k]+T*A[j,i]*A[i,k] for j,k in product(J,repeat=2)}
    bp+=per(B,J); bl+=pair(B,J)
    p+=sum(X[i,j]*X[i,k] for j,k in combinations(J,2))
    h+=sum(X[i,r]*A[i,j]*A[j,k]*A[k,i] for j,k,r in permutations(J))
    m+=mul(X[i,j] for j in J)
    if i==3:
        # In a different identity, compress a triple to a pair with coefficient T.
        C={(j,k):A[j,k]+T*A[j,2]*A[2,k] for j,k in product((0,1),repeat=2)}
        xx,yy,zz=X[0,2],X[1,2],X[0,1]
        rr=A[0,2]*A[2,1]*A[1,0]+A[0,1]*A[1,2]*A[2,0]
        assert C[0,0]*C[1,1]+L*C[0,1]*C[1,0]-per(A,(0,1,2)) == \
            (T-1)*(xx+yy)+(L-1)*zz+(1+L)*T**2*xx*yy+(L*T-1)*rr
assert bp == 4+2*u+v+T*(2*u+3*v+4*w+4*z)+2*T**2*(p+h)+6*T**3*m
assert bl == 2*u+T*(3*v+4*w)+T**2*(p+h)+3*T**3*m
G=2*(L-1+T)*u+3*(L*T-1+T)*v+4*(L*T-1+T)*w-4*(1-T)*z+(2+L)*T**2*(p+h+3*T*m)
assert bp + L*bl - 4*per(A,I)==G
print("exact symbolic identities OK; combined polynomial:",len(G),"monomials")

# Direct repeated permanents by expansion of the row polynomial:
# F_k(A) = [x_1^k ... x_n^k] product_i(sum_j A_ij x_j)^k.
# Pairs (a,b) below denote exact Gaussian integers a+i*b.
def conj(z):return (z[0],-z[1])
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def mult(z,w):return (z[0]*w[0]-z[1]*w[1],z[1]*w[0]+z[0]*w[1])
def gsum(terms):
    out=(0,0)
    for z in terms: out=add(out,z)
    return out
def gram(V):
    return [[gsum(mult(conj(x),y) for x,y in zip(r,s)) for s in V] for r in V]
def F(A,k):
    n=len(A)
    cs={(0,)*n:(1,0)}
    for row in A:
        for _ in range(k):
            nxt={}
            for t,x in cs.items():
                for j,y in enumerate(row):
                    if t[j]>=k or y==(0,0): continue
                    u=t[:j]+(t[j]+1,)+t[j+1:]
                    nxt[u]=add(nxt.get(u,(0,0)),mult(x,y))
            cs=nxt
    x,y=cs.get((k,)*n,(0,0))
    assert y==0
    return x
def abs2(x): return x[0]**2+x[1]**2
def delta(A):
    return sum(abs2(A[j][k])*mul(A[t][t][0] for t in range(4) if t not in (j,k))
               for j,k in combinations(I,2))
from random import Random
r=Random(471018)
mats=[ [[(int(i==j),0) for i in I] for j in I],
       [[(1,0)] for i in I],
       [[(4*int(i==j)-1,0) for i in I] for j in I],
       [[(3,0),(0,0)],[(1,0),(2,0)],[(1,0),(-1,2)],[(1,0),(-1,-2)]] ]
for rank in range(1,5):
    for _ in range(9):
        mats.append([[(r.randint(-3,3),r.randint(-3,3)) for j in range(rank)] for i in I])
checks=0
for V in mats:
    A=gram(V)
    f=F(A,1)
    for k in range(2,10):
        target=Q(f) if k==2 else f+Q(delta(A),200)
        assert F(A,k)>=target**k
        checks+=1
print(checks,"direct integer power checks passed (finite tests, not the proof)")
print("All checks passed.")

