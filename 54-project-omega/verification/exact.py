#!/usr/bin/env python3
"""Integer/rational stress certificates. No prior data, no network, no nonstandard imports.
Run: python3 exact.py. Failing an assertion is a failed check. Theorems in the paper
cover arbitrary sizes; this program certifies only the finite instances it enumerates.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product, combinations_with_replacement
from math import comb, prod, factorial
from functools import lru_cache
import json

if not __debug__: raise RuntimeError("Run with assertions enabled")
def S(n,d):return comb(n+d*d-1,n)
@lru_cache(None)
def parts(n,d,m):
    if n==0:return [()]
    if d==0:return []
    return [(i,)+p for i in range(1,min(n,m)+1) for p in parts(n-i,d-1,i)]
def levels(n,d):return parts(n,d,n)
def down(p):
    for i,x in enumerate(p):
        if i+1==len(p) or p[i+1]<x:
            yield tuple(v for v in p[:i]+(x-1,)+p[i+1:] if v)
@lru_cache(None)
def tab(p):return sum(tab(q) for q in down(p)) if p else 1
@lru_cache(None)
def dim(p,d):
    q=p+(0,)*(d-len(p))
    r=prod(F(q[i]-q[j]+j-i,j-i) for i in range(d) for j in range(i+1,d))
    assert r.denominator==1
    return r.numerator

def branching():
    stat=Counter()
    for d in range(2,7):
        for n in range(1,25):
            p=levels(n,d);q=levels(n-1,d)
            assert sum(dim(x,d)**2 for x in p)==S(n,d)
            assert sum(tab(x)*dim(x,d) for x in p)==d**n
            def w(x):return F(dim(x,d)**2,S(sum(x),d))
            m=Counter()
            for x in p:
                for y in down(x):
                    m[y]+=w(x)*F(tab(y),tab(x));stat['edges']+=1
            assert set(q)==set(m) and all(w(y)==m[y] for y in q)
            stat['level_pairs']+=1;stat['parent_partitions']+=len(p)
            # Check product formulas and the PPBT resource normalizations independently.
            p1=F(1)
            for k in range(1,n+1):
                p1*=F(n-k+1,n-k+d*d)
                assert p1==F(S(n-k,d),S(n,d))
                stat['sequential_ratios']+=1
            assert sum(tab(x)*dim(x,d)*prod(d+j-i for i,row in enumerate(x)
                       for j in range(row)) for x in p)==S(n,d)*factorial(n)
    return dict(stat)

def commutant(d,n,k):
    # All real/complex linear endomorphisms G,L such that G M_a = M_a L
    # for every degree-k monomial multiplier. This basis need not be orthogonal.
    def mon(r):return list(combinations_with_replacement(range(d*d),r))
    big,small,shifts=mon(n),mon(n-k),mon(k)
    b,s=len(big),len(small)
    h={x:i for i,x in enumerate(big)}
    order=b*b+s*s
    # Each entry equation is x=y or x=0. Last vertex means zero.
    parent=list(range(order+1))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    def link(i,j):
        i,j=root(i),root(j)
        if i!=j:parent[max(i,j)]=min(i,j)
    for shift in shifts:
        where=[h[tuple(sorted(x+shift))] for x in small]
        inverse={r:i for i,r in enumerate(where)}
        for r in range(b):
            start=b*b+inverse[r]*s if r in inverse else None
            for j,c in enumerate(where):link(r*b+c,order if start is None else start+j)
    roots={root(i) for i in range(order+1)}
    assert len(roots)==2
    for i in range(order):
        diag=(i%(b+1)==0 if i<b*b else (i-b*b)%(s+1)==0)
        assert diag==(root(i)!=root(order))
    return order
def rigid():
    count=size=0
    for d,mx in [(2,6),(3,3),(4,2)]:
        for n in range(1,mx+1):
            for k in range(1,n+1):size+=commutant(d,n,k);count+=1
    return {'instances':count,'unknowns':size,'solutions':'scalar identities only'}

def cycle_count(p):
    seen=set();c=0
    for i in range(len(p)):
        if i in seen:continue
        c+=1
        while i not in seen:seen.add(i);i=p[i]
    return c
@lru_cache(None)
def word(d,x):
    # Permutation sum W_n acting on an n-letter ket, squeezed as a dictionary.
    out=Counter()
    for p in permutations(range(len(x))):
        out[tuple(x[i] for i in p)]+=d**cycle_count(p)
    return out
def ports(d,n):
    # Q = I*W_n - sum_i J_i W_{n-1} J_i^*. Verify Q J_i=0 exactly,
    # where J_i inserts the UNnormalized Bell vector across control and port i.
    # Since on the orthogonal complement Q=I*W_n>0, this also verifies positivity.
    states=list(product(range(d),repeat=n-1))
    checks=0
    for i,x in product(range(n),states):
        z=Counter()
        for a in range(d):
            y=x[:i]+(a,)+x[i:]
            for dest,c in word(d,y).items():z[(a,)+dest]+=c
            for j,b in enumerate(y):
                if a!=b:continue
                for dest,c in word(d,y[:j]+y[j+1:]).items():
                    for u in range(d):z[(u,)+dest[:j]+(u,)+dest[j:]]-=c
        assert all(c==0 for c in z.values());checks+=1
    assert sum(word(d,x)[x] for x in product(range(d),repeat=n))==factorial(n)*S(n,d)
    return checks
def check_ports():
    result={}
    for d,mx in ((2,7),(3,5),(4,4)):
        for n in range(1,mx+1):result[f'{d},{n}']=ports(d,n)
    return result

def phases():
    # Sawtooth, cyclic boundary, k-step telescope: exact in Fourier basis.
    steps=0
    for M in range(2,129):
        r=[0]+[F(i,M) for i in range(1,M)] # ascending gives negative step at 0; shift is reversed below
        r=[F(M-1,M)]+[F(i-1,M) for i in range(1,M)]
        assert all(0<=v<=1 for v in r)
        for k in range(1,M):
            assert all(r[j]-r[(j+k)%M]==int(j==0 or j>M-k)-F(k,M) for j in range(M))
            steps+=M
    # Every shifted ladder interval stays within the program support.
    pairs=0
    for n in range(2,86):
        for k in range(1,n):
            support=set(range(n))
            for j in range(k+1):assert set(range(j,j+n-k))<=support
            p=F(n-k,n);assert p/(1-p)==F(n-k,k);pairs+=1
    return {'telescope_entries':steps,'attainer_pairs':pairs}
if __name__=='__main__':
    a={'partitions':branching(),'rigidity':rigid(),'phase':phases(),'bell_columns':check_ports()}
    a['bell_column_total']=sum(a['bell_columns'].values())
    print(json.dumps(a,sort_keys=True,indent=2))

