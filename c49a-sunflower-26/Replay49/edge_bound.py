"""Bound edge 2 -> 0 for any extension retaining the eleven fixed edges,
terminal bits, and the property that compatible accepted triples are identical.
The calculation uses only the four-state restriction and no optimizer.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import verify as v

def subs(full):
    mask=full
    while True:
        yield mask
        if not mask:
            break
        mask = (mask-1)&full

def products(words):
    # Partition into Cartesian products on 4, 10 and 10 bits.
    fibers=defaultdict(list)
    for x in words:
        fibers[x&15, (x>>4)&1023].append(x>>14)
    buckets=defaultdict(list)
    for (c,a),b in fibers.items():
        buckets[c,tuple(sorted(b))].append(a)
    result=[((c,),tuple(sorted(a)),b) for (c,b),a in buckets.items()]
    assert sorted(c+(a<<4)+(b<<14) for box in result for c,a,b in product(*box))==words
    return result

@lru_cache(None)
def third(A,B,n):
    # The third mask contains the common ones and no position of disagreement.
    return tuple({(a&b)|t for a in A for b in B for t in subs(((1<<n)-1)^(a|b))})

@lru_cache(None)
def down(A):
    return tuple({t for x in A for t in subs(x)})

def reach(edges,counts,back):
    adj=defaultdict(list)
    for (i,j),lab in edges.items():
        if back:
            i,j=j,i
        adj[i].append((j,lab))
    seen={(0,0,0),(1,1,1),(0,1,1) if back else (0,0,1)}
    todo=list(seen)
    while todo:
        s=todo.pop()
        for (i,a),(j,b),(k,c) in product(*(adj[x] for x in s)):
            t=tuple(sorted((i,j,k)))
            if counts[a,b,c] and t not in seen:
                todo.append(t)
                seen.add(t)
    return seen

def main():
    for m in range(64):
        assert set(subs(m))=={i for i in range(64) if (i & m)==i}
    graph=v.graph(26)
    edge=(2,0)
    assert graph[edge]==5
    fixed={e:i for e,i in graph.items() if max(e)<4 and e!=edge}
    assert len(fixed)==11 and 5 not in fixed.values()
    lists=[v.words(str(i),24) for i in range(11)]
    # Label 5 is omitted from all prefix and suffix paths.
    cols=[products(xs) for xs in lists]
    counts=v.count(lists)
    R,T=reach(fixed,counts,False),reach(fixed,counts,True)
    assert len(R)==len(T)==12
    def forbidden(x,y):
        return (tuple(sorted((2,x[0],y[0]))) in R and
                tuple(sorted((0,x[1],y[1]))) in T)
    # One 1024-bit integer per (low, middle) pair. Bit b=1 rules out that word.
    ruled=[0]*(1<<14)
    def mark(L,A,B):
        mask=sum(1<<b for b in B)
        for c,a in product(L,A):
            ruled[c+(a<<4)] |= mask
    for e,f in combinations_with_replacement(fixed,2):
        if forbidden(e,f):
            for x,y in product(cols[fixed[e]],cols[fixed[f]]):
                mark(*(third(a,b,n) for a,b,n in zip(x,y,(4,10,10))))
    # Two repetitions of the candidate plus a fixed word exclude its subsets.
    witnesses=set()
    for e,i in fixed.items():
        if forbidden(edge,e):
            witnesses.update(lists[i])
            for x in cols[i]:
                mark(*(down(a) for a in x))
    pool=set()
    for lo,bits in enumerate(ruled):
        live=((1<<1024)-1)^bits
        while live:
            bit=live & -live
            pool.add(lo+((bit.bit_length()-1)<<14))
            live-=bit
    assert len(pool)==4148 and set(lists[5])<=pool
    assert forbidden(edge,edge)
    def clash(x,y):
        both=x&y
        # A third copy of the smaller word works for comparable words.
        if both in (x,y):
            return True
        return any((both|t) in witnesses for t in subs(((1<<24)-1)^(x|y)))
    used=set()
    for row in Path('matching.txt').read_text().splitlines():
        x,y=map(int,row.split())
        assert x!=y and {x,y}<=pool and not used.intersection((x,y))
        assert clash(x,y)
        used.update((x,y))
    assert len(used)==2*1143
    upper=len(pool)-len(used)//2
    assert upper==len(lists[5])==3005
    print('PASS 4148 candidates, 1143 disjoint incompatible pairs, edge maximum',upper)

if __name__=='__main__':
    main()
