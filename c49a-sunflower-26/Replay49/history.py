"""Check the public four-state masks, Gupta's exchange, and the exact four-state counts."""
from pathlib import Path
from hashlib import sha256
from itertools import product
import verify as v
import rate

def main():
    graph = v.graph(26)
    assert [e for e,t in graph.items() if t==5] == [(2,0)]
    edges = {(i,j):t for (i,j),t in graph.items() if max(i,j)<4}
    order = [(0,1),(1,1),(0,0),(1,0),(2,0),(0,2),(2,2),(2,3),(3,0),(3,2),(3,3),(2,1)]
    assert set(order)==set(edges)
    labels = [graph[edge] for edge in order]
    data = [v.words(str(i),24) for i in range(11)]
    initial=v.words('initial-20',24)
    changed=v.words('gupta-edge-20',24)
    assert sha256(Path('gupta-edge-20.txt').read_bytes()).hexdigest()=='b4956ae21855e498fc3852fcde03d677840d7684afcef1009a58dd326ca51a57'
    assert len(initial)==2635 and len(changed)==2744
    assert set(initial)-set(changed)==set(v.words('gupta-removed-20',24))
    assert set(changed)-set(initial)==set(v.words('gupta-added-20',24))
    assert len(set(changed)-set(initial))==114
    current=set(data[5])
    print('On edge 2 to 0 the input adds',len(current-set(changed)),'and removes',len(set(changed)-current),'relative to Gupta.')
    for idx,(words,expected,floor) in enumerate([
        (initial,'2346a8dbfdbef224d52117a9b336ceb3cb7290c4e85911694d7a40fbdae6ce73',1570595149478801),
        (changed,'8026130b59b4c6525356488fd3b758fe8082cabe4702076be56cf7c810b4ac74',1570595192910229)]):
        data[5]=words
        if not idx:
            digest=sha256()
            for i,j in sorted(order):
                digest.update(('%d %d\n'%(i,j)).encode())
                digest.update(''.join(str(x)+'\n' for x in data[graph[i,j]]).encode())
            assert digest.hexdigest()=='082e63e750fc9f26bbe4b48bd4bbf9e29953504691a60da8c994c2fef40246ca'
        C=v.count(data)
        raw=''.join('%d %d %d %d\n'%(a,b,c,C[labels[a],labels[b],labels[c]]) for a,b,c in product(range(12),repeat=3))
        assert sha256(raw.encode()).hexdigest()==expected
        sizes=list(map(len,data))
        assert v.check(4,edges,sizes,C)==12
        v.ordered_closure(4,edges,sizes,C)
        M=[[sizes[edges[i,j]] if (i,j) in edges else 0 for j in range(4)] for i in range(4)]
        assert rate.floor_rate(M,10**15)==floor
        print('PASS history',idx,'1728 counts, 15-place lower bound numerator',floor)
if __name__=='__main__':
    main()
