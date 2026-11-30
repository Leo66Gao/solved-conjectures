"""Exact finite verification of the 4-shadow counterexample; standard library only."""
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

def data(A,n,k=4):
    ws=[w for w in combinations_with_replacement(A,k) if sum(w)==n]
    facets={f for w in ws for f in combinations(sorted(set(w)),k-1)}
    faces=[len({F for f in facets for F in combinations(f,r)}) for r in range(1,k)]
    raw=sum(factorial(k)//prod(factorial(w.count(x)) for x in set(w)) for w in ws)
    return raw,faces,[w for w in ws if len(set(w))==k],facets

def main():
    for name,X,s in [('good',(6,8,9,12,13,18,22,24,25,31),106),
                     ('bad',(11,13,17,19,21,29,31),100)]:
        X=tuple(x+s for x in X)
        assert 3*max(X)<466
        raw,fv,strict,facets=data(X,466)
        assert (raw,fv)==(84,[7,14,7])
        assert len(strict)==int(name=='good')
        print(name,'raw',raw,'face vector',fv,'distinct',strict)
        core=set(facets)
        while core:
            metrics={r:sum(set(r)<=set(S) for S in core)
                     for S in core for r in combinations(S,2)}
            bad={S for S in core if any(metrics[r]==1 for r in combinations(S,2))}
            if not bad:
                break
            core -= bad
        assert len(core)==4*int(name=='good')
        print('peeling core:', sorted(core))

if __name__=='__main__':
    main()
