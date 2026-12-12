#!/usr/bin/env python3
"""Support checks for the auxiliary estimate. Not used in the proof reduction.
The two complementary-rank identities are proved symbolically in the text;
this script tests their indexing, margins, and exact numerical special cases.
"""
from fractions import Fraction as Q
from math import comb as C, prod

if not __debug__:
    raise SystemExit("Run Python without -O.")


def binom(x,k):
    return prod((Q(x)-i)/(i+1) for i in range(k))


margins = {(4,2):Q(3,5),(5,2):Q(11,15),(4,3):Q(9,5),(5,4):Q(43,6)}
for m,w in zip(range(4,10),[1,1,1,2,2,3]):
    assert binom(4+Q(4*w,m),3) >= m
pairs=0
for p in range(4,81):
    for h in range(2,p):
        pairs+=1
        a=p+h
        M=C(a,p)
        c=Q(h,p)+Q(1,p*(p+1))
        digits=[(a*j-1)//h for j in range(1,h)]
        assert all(y>x for x,y in zip([0]+digits,digits))
        assert digits[-1]<=a-2
        L=sum(C(x,i) for i,x in enumerate(digits,1))
        K=sum(C(x,i+1) for i,x in enumerate(digits,1))
        A=sum(C(a*i//p,i) for i in range(p))
        B=sum(C(a*i//p,i+1) for i in range(p))
        assert A==C(a-1,h)-K and B==C(a-1,h-1)-1-L
        S=(A-1)*c-B
        assert S==Q(M,a*(p+1))+1-c+L-c*K
        slack=Q(M,p+1)-S
        assert slack>=0
        estimate=(Q(a-1,a)-c*a/h * Q(h-1,h)**(h-1))*Q(M,p+1)+c-1
        assert slack>=estimate
        if (p,h) in margins:
            assert slack==margins[p,h]
        else:
            assert estimate>=0
        if h==2:
            assert estimate==Q((p-6)*(2*p*p+p-2),8*p*(p+1))
        if h==3:
            assert estimate==Q(15*p**4+23*p**3-326*p*p-120*p+360,162*p*(p+1))
print("Appendix indexing and margins:",pairs,"finite test pairs; PASS")
