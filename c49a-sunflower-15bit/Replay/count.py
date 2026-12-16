from functools import lru_cache
from itertools import product
def count(groups, bits=15):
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
