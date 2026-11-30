from collections import defaultdict, Counter, deque
from itertools import combinations, combinations_with_replacement

def analyze(facets, k):
    facet = list(facets)
    ridges = [list(combinations(f,k-2)) for f in facet]
    uses = defaultdict(set)
    for i,rr in enumerate(ridges):
        for r in rr: uses[r].add(i)
    todo=deque(r for r,v in uses.items() if len(v)==1)
    live=set(range(len(facet)))
    while todo:
        r=todo.popleft()
        if len(uses[r])!=1:continue
        i=next(iter(uses[r]));live.remove(i)
        for s in ridges[i]:
            uses[s].remove(i)
            if len(uses[s])==1:todo.append(s)
    pivots={}
    labels={r:j for j,r in enumerate(uses)}
    for rr in ridges:
        v=sum(1<<labels[r] for r in rr)
        while v and v.bit_length() in pivots:
            v^=pivots[v.bit_length()]
        if v:pivots[v.bit_length()]=v
    return len(live),len(facet)-len(pivots),len(uses)

sample={}
different_count=None;same_sizes=None
cases=0
for bits in range(1<<10):
    A=[a for a in range(10) if bits>>a&1]
    for k in range(2,min(7,len(A)+2)):
        fac=defaultdict(list)
        for s in combinations(A,k-1):
            for c in A:fac[sum(s)+c].append(s)
        exact=Counter(map(sum,combinations(A,k)))
        for n,ff in fac.items():
            live,beta,nr=analyze(ff,k)
            assert bool(exact[n])==bool(live)==bool(beta),(A,k,n)
            cases+=1
            if k==3 and different_count is None and beta>exact[n]>0:
                different_count=(A,n,len(ff),nr,live,beta,exact[n])
            if k==3 and len(ff)>=2:
                key=(n,len(A),len(ff),nr)
                g=bool(exact[n])
                if same_sizes is None and key in sample and sample[key][0]!=g:
                    same_sizes=(key,sample[key],(g,A),ff)
                sample[key]=(g,A)
print(f"{cases} exact finite comparisons: peeling, top homology, distinct coverage.")
print("top Betti differs from exact count:",different_count)
print("same target, |A|, facet and ridge counts, opposite core:",same_sizes)
