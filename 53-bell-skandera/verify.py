#!/usr/bin/env python3
"""Bell-Skandera proof: finite certificate. Python 3.9+, no dependencies.

Every comparison uses integers or fractions. The proof in the companion
paper is required for the reduction to this finite list.
"""
from fractions import Fraction as F
from math import comb as C, factorial, prod
from collections import Counter
if not __debug__:
    raise SystemExit("Run Python without -O so assertions are enabled.")


def raise_K(m, k):
    """Classical binomial expansion, replace C(a,i) by C(a,i+1)."""
    total = 0
    while k and m:
        a = k
        while C(a + 1, k) <= m:
            a += 1
        total += C(a, k + 1)
        m -= C(a, k)
        k -= 1
    assert m == 0
    return total


def shadow(n, j):
    """Lower shadow of first n j-subsets in colex order."""
    if n == 0:
        return 0
    a = j
    while C(a + 1, j) <= n:
        a += 1
    return C(a, j - 1) + shadow(n - C(a, j), j - 1)


def product(d, t, r):
    # Safe upper bound even at k = 2.
    return prod((t + (j + 1)*r)/(t + j) for j in range(1, d-t+1))


def endpoints():
    R = F(21, 25)
    L = [product(13, t, R) for t in range(1, 9)] + [product(14, 9, R)]
    assert max(L) < F(5, 4)
    assert (5*R**2/(1+R)**2)**13 > F(5, 4)**2
    assert F(5, 3)*R > F(5, 4)
    print("r=21/25: largest of 9 comparisons =", max(L))
    for t, r, d in ((4, F(6,5), 20), (3, F(7,6), 17), (2, F(11,10), 28), (1, F(1), 28)):
        g2 = 5*r**2/(1+r)**2
        # The consecutive-degree quotient of the product is
        # r + (t + (1-t)r)/(d+1). This decreases in d.
        c = t + (1-t)*r
        assert c > 0
        assert (r + c/(d+1))**2 < g2
        if t >= 3:
            assert (r + c/d)**2 > g2
        assert product(d, t, r)**2 < g2**d
        print("endpoint check:", (t, str(r), d), "OK")
    for t, d, left in ((2,28,F(11,10)),(3,13,F(7,6))):
        for r in (left,F(6,5)):
            assert 5 > (1+r)**2
            assert (r**(t-1)*(r-1))**2*(5/(1+r)**2)**d > F(1,9)
    print("block inequalities: OK")
    for t in range(3, 6):
        d = 5 + t
        losses = [F(shadow(n, 6), C(d, 5))-F(6*n, 5*C(d, 6))
                  for n in range(C(d,6)+1)]
        assert max(losses) <= F(1,5)
        print("colex k=5,t=%d: max(v-6u/5) =" % t, max(losses))


def small():
    counts = Counter()
    pairs = 0
    for d in range(3,28):
        for k in range(2 if d <= 12 else d-2, d):
            pairs += 1
            t = d-k
            c = C(d, k)
            # Upper bound floor(C(k+1+5t/3,k)), lower bound C(d,k).
            top = prod(5*t + 3*(j+1) for j in range(1, k+1)) // (3**k * factorial(k))
            for m in range(c, top+1):
                n = raise_K(m,k) + 1
                u, v = (k+1)*n, t*m  # q0 = u / v
                if 3*u > 5*v:
                    counts["ratio"] += 1
                elif 3*m*v**(k-1) < 5*c*u**(k-1):
                    counts["trace"] += 1
                else:
                    # At both q0 and 5/3 the evaluation-at-one bound is
                    # strictly larger than m/c. Clear denominators and square.
                    for a,b in ((u,v),(5,3)):
                        assert 5**d*c**2*a**(2*k)*b**(2*t) > m*m*(a+b)**(2*d), (d,k,m,n,a,b)
                    counts["evaluation"] += 1
    print("finite reduction:", pairs, "degree/rank pairs,", sum(counts.values()), "triples")
    print("exclusions:", dict(counts))


if __name__ == "__main__":
    endpoints()
    small()
    print("PASS")
