"""Python 3.9+. Verify the files in this directory. Run without -O."""
import sys
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import rate

if not __debug__:
    raise SystemExit("Re-run without optimization. Assertions are part of the proof.")
def words(name,bits):
    a = list(map(int,Path(name+'.txt').read_text().split()))
    assert a and a==sorted(set(a)) and min(a)>=0 and max(a)<1<<bits, name
    return a

def count(groups, bits=24):
    # 0 means no suffix. 1 means the empty word at depth zero.
    children = [None,None]
    nodes = {}
    def build(xs,n):
        if not xs:
            return 0
        if n==0:
            assert xs==[0]
            return 1
        half = [[],[]]
        for x in xs:
            half[x&1].append(x>>1)
        key = tuple(build(part,n-1) for part in half)
        if key not in nodes:
            nodes[key] = len(children)
            children.append(key)
        return nodes[key]
    roots = [build(g,bits) for g in groups]
    def ordered(a,b,c):
        # The predicate is symmetric. Permuting inputs does not divide the count.
        if 0 in (a,b,c):
            return 0
        return visit(*sorted((a,b,c)))
    @lru_cache(None)
    def visit(a,b,c):
        if a==1:
            assert b==c==1
            return 1
        x,X = children[a]
        y,Y = children[b]
        z,Z = children[c]
        return (ordered(x,y,z) + ordered(X,y,z) + ordered(x,Y,z)
                + ordered(x,y,Z) + ordered(X,Y,Z))
    return {ijk:ordered(*(roots[i] for i in ijk)) for ijk in product(range(len(groups)),repeat=3)}


def graph(n):
    edges = {}
    for line in Path('edges%d.txt'%n).read_text().splitlines():
        i,j,l = map(int,line.split())
        assert 0<=i<n and 0<=j<n and 0<=l<28 and (i,j) not in edges
        edges[i,j]=l
    return edges

def check(n,edges,sizes,counts):
    # The left bit equals the initial state. The right bit complements the final one.
    out=[[] for _ in range(n)]
    for (i,j),a in edges.items():
        out[i].append((j,a))
    seen={(0,0,0),(0,0,1),(1,1,1)}
    todo=list(seen)
    while todo:
        s=todo.pop()
        for (i,a),(j,b),(k,c) in product(*(out[u] for u in s)):
            hits=counts[a,b,c]
            if hits==0:
                continue
            t=tuple(sorted((i,j,k)))
            if i==j==k:
                assert s[0]==s[2] and a==b==c and hits==sizes[a], (s,t,a,b,c,hits)
            assert t!=(0,1,1), (s,t)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return len(seen)

def ordered(n,edges,sizes,counts):
    # Separate check. No sorting or certified set of states. Count paths and
    # ordered compatible triples with multiplicity for the first few lengths.
    out=[[] for _ in range(n)]
    for (i,j),a in edges.items():
        out[i].append((j,a))
    pairs={s:1 for s in product((0,1),repeat=3) if sum(s)!=2}
    walks=[1,1]+[0]*(n-2)
    for length in range(8):
        total=sum(v for s,v in pairs.items() if max(s)<2 and sum(s)!=1)
        assert total==sum(walks[:2]), (length,total,walks[:2])
        nxt=Counter()
        for (u,v,w),freq in pairs.items():
            for (i,a),(j,b),(k,c) in product(out[u],out[v],out[w]):
                if counts[a,b,c]:
                    nxt[i,j,k]+=counts[a,b,c]*freq
        pairs=nxt
        walks=[sum(walks[i]*sizes[a] for (i,j),a in edges.items() if j==k) for k in range(n)]


def restriction(groups,e,C):
    # Preserve the four-state edge order for the 1,728 counts.
    keys=[(0,1),(1,1),(0,0),(1,0),(2,0),(0,2),(2,2),(2,3),(3,0),(3,2),(3,3),(2,1)]
    assert set(keys)=={(i,j) for i,j in e if max(i,j)<4}
    digest=sha256()
    M=[[0]*4 for _ in range(4)]
    for i,j in sorted(keys):
        digest.update(('%d %d\n'%(i,j)).encode())
        w=groups[e[i,j]]
        digest.update(''.join(str(x)+'\n' for x in w).encode())
        M[i][j]=len(w)
    assert digest.hexdigest()=='ce531c5b1984db2ad35a1714d84e5a8ba0483f159216219ff7311ef25bea3811'
    assert rate.floor_rate(M,10**20)==157059519291022962708
    labels=[e[k] for k in keys]
    lines=''.join('%d %d %d %d\n'%(i,j,k,C[labels[i],labels[j],labels[k]])
                  for i,j,k in product(range(len(keys)),repeat=3))
    assert sha256(lines.encode()).hexdigest()=='8026130b59b4c6525356488fd3b758fe8082cabe4702076be56cf7c810b4ac74'
    print('All 12 edges and 1728 ordered counts match the four-state restriction.')

def ordered_closure(n,edges,sizes,C):
    # Independently enumerate the full directed product graph. Find every
    # ordered triple that can finish compatibly, working backwards.
    inc=[[] for _ in range(n)]
    for (i,j),a in edges.items():
        inc[j].append((i,a))
    seen={t for t in product((0,1),repeat=3) if sum(t)!=1}
    queue=list(seen)
    while queue:
        t=queue.pop()
        for (i,a),(j,b),(k,c) in product(*(inc[u] for u in t)):
            if C[a,b,c] and (i,j,k) not in seen:
                seen.add((i,j,k))
                queue.append((i,j,k))
    # An accepting path may visit only triples from 'seen'. Every such path
    # begins on the diagonal and all surviving steps from it are identical.
    assert {t for t in product((0,1),repeat=3) if sum(t)!=2 and t in seen}=={(0,0,0),(1,1,1)}
    out=[[] for _ in range(n)]
    for (i,j),a in edges.items():
        out[i].append((j,a))
    for u in range(n):
        for (i,a),(j,b),(k,c) in product(out[u],repeat=3):
            if (i,j,k) in seen and C[a,b,c]:
                assert i==j==k and a==b==c and C[a,b,c]==sizes[a]
    print('Reverse closure passed with',len(seen),'ordered state triples.')

def controls(n,edges,sizes,C):
    bad=C.copy()
    x=edges[1,1]
    bad[x,x,x]+=6
    swap=edges.copy()
    assert (3,1) not in swap
    swap[3,1]=swap.pop((3,3))
    for e,c in ((edges,bad),(swap,C)):
        for method in (check,ordered,ordered_closure):
            try:
                method(n,e,sizes,c)
            except AssertionError:
                continue
            raise RuntimeError('failed rejection test '+method.__name__)

def main():
    groups=[words(str(i),24) for i in range(28)]
    sizes=list(map(len,groups))
    C=count(groups)
    assert len(C)==28**3
    assert len(sys.argv)==2
    assert ['%d %d %d %d'%(*t,v) for t,v in C.items()]==Path(sys.argv[1]).read_text().splitlines()
    print('Matched all',len(C),'ordered counts against C++')
    toy=[[1,2,4],[0,3,5,7],[1,4,5,6]]
    for (i,j,k),value in count(toy,3).items():
        assert value==sum((x&y)==(y&z)==(x&z) for x,y,z in product(toy[i],toy[j],toy[k]))
    edges4={k:t for k,t in graph(26).items() if max(k)<4}
    assert check(4,edges4,sizes,C)==12
    ordered_closure(4,edges4,sizes,C)
    ordered(4,edges4,sizes,C)
    controls(4,edges4,sizes,C)
    M4=[[sizes[edges4[i,j]] if (i,j) in edges4 else 0 for j in range(4)] for i in range(4)]
    print('Four-state restriction, floor',rate.floor_rate(M4,10**20),'/ 10^20')
    rate.witness(M4,rate.floor_rate(M4,10**20),10**20)
    for n,ne,h,p in [(20,79,660,157059527326110248686),(26,100,1365,157059527326110261410)]:
        e=graph(n)
        assert len(e)==ne and set(e.values())==set(range(28))
        restriction(groups,e,C)
        assert check(n,e,sizes,C)==h
        ordered_closure(n,e,sizes,C)
        ordered(n,e,sizes,C)
        controls(n,e,sizes,C)
        print(n,'states,',ne,'edges,',h,'reachable triples. Short walks and six rejection tests passed.')
        M=[[sizes[e[i,j]] if (i,j) in e else 0 for j in range(n)] for i in range(n)]
        assert rate.floor_rate(M,10**20)==p
        print('Strict rate above',p,'/ 10^20')
        rate.witness(M,p,10**20)
    print('PASS')
if __name__=='__main__':
    main()
