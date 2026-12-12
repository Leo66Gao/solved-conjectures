#!/usr/bin/env python3
"""Independent finite replay without a binomial-raising implementation.
Uses explicit sets in colex order to build the actual shadow; no third-party
packages, arguments, or files required.  Run with Python 3.9 or later.
"""
from math import comb
from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise SystemExit("Run Python without -O.")


def colex(k, upto):
    if k == 0:
        yield ()
    else:
        for i in range(k, upto+1):
            for tail in colex(k-1, i-1):
                yield (i,) + tail


def add(s, A):
    for i in range(len(A)):
        s.add(A[:i]+A[i+1:])


def binomial(x, k):
    result = Q(1)
    for i in range(k):
        result *= (x-i)/(i+1)
    return result


def aux():
    # The product endpoints checked instead as generalized binomials.
    for t,r,d in ((4,Q(6,5),20),(3,Q(7,6),17),(2,Q(11,10),28),(1,Q(1),28)):
        def test(e):
            k = e-t
            return (binomial(k+1+t/r,k) / comb(e,k))**2 * r**(2*k) * ((1+1/r)**2/5)**e
        assert test(d) < 1 and test(d) > test(d+1)
        if t > 2:
            assert test(d) > test(d-1)
        if t in (2,3):
            lower_degree = 28 if t == 2 else 13
            for z in [r,Q(6,5)]:
                q = 1/z
                bound = (5/(1+q)**2)**lower_degree * q**(2*(lower_degree-t)) * (1-q)**2
                assert bound > Q(1,9)
    r = Q(21,25)
    for t in range(1,10):
        k=max(5,13-t)
        value = r**k * binomial(k+1+t/r,k) / comb(t+k,k)
        assert value < Q(5,4) and value**2 < (5/(1+1/r)**2)**13
    for t in range(2,6):
        s=set()
        d=5+t
        for n,A in enumerate(colex(6,d),1):
            add(s,A)
            assert 5*len(s)*comb(d,6) <= (comb(d,6)+6*n)*comb(d,5)
    print("Independent endpoints and explicit small shadows: PASS")


def finite():
    counts = Counter()
    tau = Q(5,3)
    total_sets = 0
    for d in range(3,28):
        for k in range(2,d):
            t=d-k
            if d>12 and t>2:
                continue
            B=comb(d,k)
            x=k+1+t*tau
            end=int(binomial(x,k))
            s=set()
            m=B
            for n,A in enumerate(colex(k+1,int(x)+1),1):
                total_sets+=1
                add(s,A)
                # n is the first shadow size violation for all m
                # in [previous size, new size).
                while m<=end and m<len(s):
                    q=Q(n,comb(d,k+1))/Q(m,B)
                    b=Q(m,B)
                    if q>tau:
                        counts['ratio']+=1
                    elif tau*q**(k-1)>b:
                        counts['trace']+=1
                    else:
                        for z in [q,tau]:
                            assert (b/z**k)**2 < (5/(1+z)**2)**d, (d,k,m,n,z)
                        counts['evaluation']+=1
                    m+=1
                if m>end:
                    break
            assert m==end+1
    print("Explicit top sets visited:",total_sets)
    print("Triple exclusions:",dict(counts))
    assert counts=={'ratio':180062,'trace':154385,'evaluation':7382}
    print("PASS")


if __name__=="__main__":
    aux()
    finite()
