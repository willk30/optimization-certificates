"""Integer rate interval and a separate finite lower witness."""
def floor_rate(M,den):
    # For v>0, min_i (Mv)_i/v_i <= spectral radius <= max_i (Mv)_i/v_i.
    def step(v):
        return [sum(a*b for a,b in zip(row,v)) for row in M]
    v = [1]*len(M)
    for _ in range(512):
        v = step(v)
    assert min(v)>0
    w = [x*den**24 for x in step(v)]
    left,right=den,2*den
    while right-left>1:
        k=(left+right)//2
        if all(k**24*a < b for a,b in zip(v,w)):
            left=k
        else:
            right=k
    assert all(left**24*a < b < right**24*a for a,b in zip(v,w))
    return left

def witness(M,p,d):
    # Entrywise lower approximations of (M/q^24)^(2^r).
    s=10**80
    A=[[v*s*d**24//p**24 for v in row] for row in M]
    for r in range(85):
        total=sum(A[i][j] for i in (0,1) for j in (0,1))
        if 100*total*d**2>101*s*p**2:
            print('squarings',r,'scaled accepted sum',total)
            print('length',2**r,'points',24*(2**r)+2)
            return r
        A=[[sum(x*y for x,y in zip(row,col))//s for col in zip(*A)] for row in A]
    raise RuntimeError('inconclusive')

