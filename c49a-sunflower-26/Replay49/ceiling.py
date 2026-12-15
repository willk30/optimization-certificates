"""A uniform upper bound for the specific repeated tail, not for sunflower capacity."""
from pathlib import Path
import verify

def main():
    # After state 25, repeat the last pair of states. New odd states can step
    # forward to the next even state except when truncated. All other new
    # edges copy the offsets and labels in rows 24,25.
    graph=verify.graph(26)
    assert {(i,j):k for (i,j),k in graph.items() if i>=24} == {
        (24,22):13,(24,23):14,(24,24):7,(24,25):8,(25,24):23,(25,25):4}
    assert graph[23,24]==11
    size=[len(verify.words(str(i),24)) for i in range(28)]
    n=40
    e={(i,j):size[k] for (i,j),k in graph.items()}
    for i in range(26,n,2):
        e[i-1,i]=size[11]
        for (u,v),label in graph.items():
            if u>=24:
                e[u+i-24,v+i-24]=size[label]
    # Search for a positive vector with a two-periodic tail. The last odd
    # row's missing forward edge goes to a copy of the last even coordinate.
    def step(v):
        out=[0]*n
        for (i,j),k in e.items():
            out[i]+=v[j]*k
        out[-1]+=size[11]*v[-2]
        return out
    v=[1]*n
    for _ in range(1700):
        w=step(v)
        v=[x*10**65//w[1] for x in w]
    # Verify directly. Rounding in the search carries no proof obligation.
    assert min(v)>0
    d=10**20
    upper=157059538467948451354+1
    lhs=step(v)

    # Even states 40,42,... see only the periodic tail, unlike state 38.
    even=(size[13]+size[7])*v[-2]+(size[14]+size[8])*v[-1]
    while not (all(y*d**24 < upper**24*x for x,y in zip(v,lhs)) and even*d**24 < upper**24*v[-2]):
        upper+=1
        if upper>157059538467948461354: raise ValueError("tail vector insufficient")
    # All subsequent odd states use the same inequality as state 39.
    # Removing outgoing edges at any truncation can only reduce the left side.

    print('Fixed repeated tail only: every finite extension has rate below',upper,'/ 10^20')
if __name__=='__main__':
    main()
