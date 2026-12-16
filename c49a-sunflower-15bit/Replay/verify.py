"""Run with Python 3.9+ and assertions enabled. No external modules."""
if not __debug__:
    raise SystemExit("Assertions must be enabled.")
from itertools import product
from pathlib import Path

import rate
import tree
from count import count

P = 157162506806634606505
D = 10**20
N = 881524141771149290396630692141093
V = [10**38, 97401822377511312756277113717253615350,
     13169308965138587943661420391984455345, 23619201921960065130534732501541081048]
M = [[562,324,12,10], [507,361,0,0], [82,35,0,0], [140,64,41,2]]
# Describe allowed triples by their six forbidden sorted triples.
BAD = {(0,0,2),(0,0,3),(0,1,1),(0,1,3),(1,1,2),(1,1,3)}
R = {t for t in product(range(4),repeat=3) if tuple(sorted(t)) not in BAD}
ROOT = Path(__file__).resolve().parent

def inputs(groups):
    assert len(groups) == 16
    for i,g in enumerate(groups):
        assert len(g) == M[i//4][i%4]
        assert sorted(set(g)) == g and all(0 <= x < 2**15 for x in g)

def routes(groups,counts,rel):
    assert all((i,i,i) in rel for i in range(4))
    for t in product(range(2),repeat=3):
        if sum(t)!=2:
            assert t in rel
        if t in rel and sum(t)!=1:
            assert len(set(t)) == 1
    assert set(counts) == set(product(range(16),repeat=3))
    for e,n in counts.items():
        i,j,k = e
        assert 0 <= n <= len(groups[i])*len(groups[j])*len(groups[k])
        if i==j==k:
            assert n == len(groups[i])
        if n and (i//4,j//4,k//4) in rel:
            dst = (i%4,j%4,k%4)
            assert dst in rel, e
            if dst[0] == dst[1] == dst[2]:
                assert i == j == k, e

def growth(p):
    assert min(V)>0 and p**15 * 10**30 < N * D**15
    for i,row in enumerate(M):
        assert N * V[i] <= sum(a*b for a,b in zip(row,V)) * 10**30
        assert row[0] + row[1] > 0

def lean_inputs(groups):
    src = ROOT.parent/'Lean'
    assert tree.source(groups) == (src/'Data.lean').read_text()
    states = (src/'States.lean').read_text()
    mask = sum(1 << (16*i+4*j+k) for i,j,k in R)
    assert hex(mask) in states
    assert '!['+', '.join('!'+str(t) for t in M)+']' in states
    vector = (src/'Vector.lean').read_text()
    assert str(N) in vector and '!'+str(V) in vector
    for f in ('Parameters','Result','Audit'):
        assert str(P) in (src/(f+'.lean')).read_text()

def reject(f,*args):
    try:
        f(*args)
    except AssertionError:
        return
    raise RuntimeError('Invalid certificate passed a control')

def controls(groups,C):
    reject(inputs, [groups[0][1:]]+groups[1:])
    reject(inputs, [[groups[0][1]]+groups[0][1:]]+groups[1:])
    reject(inputs, [groups[0][:-1]+[1<<15]]+groups[1:])
    reject(routes,groups,{**C,(0,0,0):C[0,0,0]+1},R)
    # Source 000 permits a step, destination 002 is forbidden.
    assert C[0,0,2] == 0
    reject(routes,groups,{**C,(0,0,2):1},R)
    # Source 001, destination 000. Distinct edges cannot merge.
    assert C[0,0,4] == 0
    reject(routes,groups,{**C,(0,0,4):1},R)
    reject(routes,groups,C,R-{(0,0,1)})
    reject(growth,P+1)

def main():
    E = tree.read()
    inputs(E)
    lean_inputs(E)
    print('PASS 16 lists,',sum(map(len,E)),'edge choices, Lean data and parameters')
    C = count(E,bits=15)
    routes(E,C,R)
    rows = ''.join(f'{a} {b} {c} {n}\n' for (a,b,c),n in C.items())
    assert rows.encode() == (ROOT/'counts.txt').read_bytes()
    print('PASS',len(C),'ordered counts,',sum(C.values()),'compatible triples')
    assert 10000*P > 15715*D
    v = [38,37,5,8]
    assert [sum(a*b for a,b in zip(row,v)) - 881*x
            for row,x in zip(M,v)] == [6,26,6,861]
    assert all(row[0]+row[1] >= x for row,x in zip(M,v))
    assert 3143**15 < 881*2000**15
    print('PASS short vector witness above 1.5715')
    growth(P)
    assert rate.floor_rate(M,D) == P
    print('PASS exact open rate interval',P,P+1,'over',D)
    rate.witness(M,P,D)
    controls(E,C)
    print('PASS all eight negative controls')

if __name__ == '__main__':
    main()
