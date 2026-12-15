"""Recompute scalar dual objectives and dense residual matrices from the public Leaf data.
No Lean runtime, word trees, packed dot products, precomputed row deltas or numerical tolerances."""
import sys, re, ast, math, hashlib
if not __debug__:raise RuntimeError("Enable Python assertions")
from fractions import Fraction as F
from decimal import Decimal as D
from pathlib import Path
from itertools import combinations
from collections import defaultdict
ROOT = Path(sys.argv[1] if len(sys.argv)>1 else ".")
DATA_DIGESTS = {0: '16d29e135054e8e0ed7f70b49656e88ee39d47c785e61b366b9d2ae347944f53', 1: '876f6e84543a5a5008b9bcb2b1cfd2ecc737cbf369428e6a22b29868d9794a13', 2: 'db44e9af77f14a6decf06f92b08f849e42a48d84758fa4bd432ae0834521a0b8', 3: '9f17b40b2f26c08caff1c158a7d20d609ba1426917dcbb45e34e01073c5a7e28', 4: '794a730bbf87ef383e376906065c234dce713a8231b2aa3cd82736eac55617fe', 5: '7a457271601cea0b3d93cbf1f54248f6b565842dac2223f643d3c3f34542b690', 6: '0bb90e27359f79762835180ddd5b0f80db3d0e23ba8858ff86760ede6a341eb9', 7: '8a7110630a2307f53af4b9c50f73a6843d9081e6328915a207135eeb83b0e7f0', 8: '55cc9e6cb3d223afabad8d66dc88c7a33280d610dd08ca4e7a16733f8c0ff11f', 9: '5712df38771b4ca82b10eca9588690db9bab6839779067a5c4118f9356ff6ec9', 10: '780b40802aad3cad7c61e924580c0c02f39666bfd9eb5a3b46f606104046a92b', 11: 'ab772ec5ee60166da0f61bd909ec108e8d24f5275d1dea1627eb982c07c74b63', 12: '5b0292d75c20a8d317d8a6727eabf6e806ff7edef46ee9e430721ae0703488bf', 13: '653e8e30b997a4de9175554f154526fd3c014755b88a4fde8c46f9b06250ecbc', 14: '149cc293f963a71bae27e28cb5eaa492df14d36e5aec083c44c887b965ed4087', 15: 'c0965ca046fed544e52a67ff69269159996232e4beb32782ab0c582b97c54282'}
TARGET=F(3806364264,10**10)
def dec(x):return D(x.numerator)/D(x.denominator)
def verify(leaf):
 raw=(ROOT/"Erdos36LowerBound/Certs"/f"Leaf{leaf}Data.lean").read_bytes()
 assert hashlib.sha256(raw).hexdigest()==DATA_DIGESTS[leaf], "data differ from the pinned leaf"
 s=raw.decode()
 spec=re.search(r'def spec : LeafSpec := \{([^}]+)\}',s)[1]
 def val(k):return int(re.search(r'\b'+k+r' := \(?(-?\d+)',spec)[1])
 n=val("n");h=n//2
 lo=F(val("hLoNum"),val("hLoDen"));hi=F(val("hHiNum"),val("hHiDen"))
 a,b,g0,g2,s1,theta=map(val,'alpNat betInt g0Nat g2Nat s1Int thetaNat'.split())
 v=val("varNum12") if 'varNum12' in spec else 8
 assert 2<=n<=500 and 2*h==n and 0<=lo<hi<=F(1,2) and v==(5 if not leaf else 8) and min(a,g0,g2,theta)>=0
 lag=ast.literal_eval(re.search(r'xLags := (\[.*?\])',spec)[1])
 chunks=defaultdict(list)
 for field,j,body in re.findall(r'^def (muC|lamC|nuC|tC|(?:pF|pR|uS)16_[oe])_(\d+) : List (?:Nat|Int) := \[(.*?)\]$',s,re.M):
  x=chunks[field]
  assert len(x)==int(j)*(32 if field=="muC" else 16)
  x.extend(int(z,0) for z in re.findall(r'0x[0-9a-fA-F]+|-?\d+',body))
 mu,lam,nu,t=[chunks[k+'C'] for k in ('mu','lam','nu','t')]
 assert (len(mu),len(lam),len(nu),len(t))==(2*n+1,h+1,h+1,h) and min(lam)>=0
 sm=[mu[n+j]+mu[n-j] for j in range(n+1)]
 dm=[mu[n+j]-mu[n-j] for j in range(n+1)]
 assert t[0]==dm[n]+2*sum(dm[1:n])
 for j in range(1,h): assert t[j-1]-t[j]==dm[j-1]+dm[j]+dm[n-j+1]+dm[n-j]
 assert all(0<j<n and 0<w<=min(mu[n+j],mu[n-j]) for j,w in lag) and [j for j,_ in lag]==sorted({j for j,_ in lag})
 assert 12*sum(j*w for j,w in lag)<=n*theta+2*max(-mu[n],0)
 # Accumulate each cut just once in full vertex space, then fold the result.
 pair=defaultdict(int); odd0=defaultdict(int); even0=defaultdict(int)
 cost=0; count=0
 for kind,flag,rest in re.findall(r'^  \.(hyp|bnd|dbnd) (true|false) (.*)$',s,re.M):
  count+=1
  single=flag=='true'
  *p,w=map(int,re.findall(r'-?\d+',rest))
  assert w>0
  fac=w*24*n**4
  if kind=='hyp':
   sb,bw,*terms=p
   vs=list(zip(terms[::2],terms[1::2]))
   assert len(terms)%2==0 and vs and all(0<i<n for i,c in vs)
   assert sorted({i for i,c in vs})==[i for i,c in vs] and abs(sb)==abs(bw)<=1
   assert (bw+sum(c for i,c in vs))%2
   cost+=(1 if single else 2)*3*(bw*bw+sum(c*c for i,c in vs)-1)*w
   for refl in range(1 if single else 2):
    z=[(n-i if refl else i,c) for i,c in vs]
    for (i,c),(j,d) in combinations(z,2):pair[i,j]-=fac*c*d
    if sb:
     weight=bw*(sb if refl else 1)
     for i,c in z:
      pair[0,i]-=fac*weight*c
      pair[n,i]-=fac*weight*sb*c
  elif kind=='bnd':
   i,j,sign=p
   assert i==0 and 1<=j<=n and single==(j==n) and abs(sign)==1
   cost+=(1 if single else 6)*w
   pair[0,j]-=fac*sign
   if not single:pair[n,n-j]-=fac*sign
  else:
   typ,i,sa,sb=p
   assert abs(sa)==abs(sb)==1
   if typ==1:
    assert not single and 0<i<n
    cost+=6*w
    for end,j,sign in ((0,i,1),(n,n-i,-1)):
     pair[end,j]-=sa*sb*fac
     odd0[end]-=sign*sa*fac
     odd0[j]-=sign*sb*fac//2
     even0[j]+=sb*fac
   else:
    assert typ==3 and i==0
    if single:
     assert sa==-sb
     cost+=w
     for j,z in ((0,sa),(n,sb)):odd0[j]-=z*fac//2
     even0[0]-=sa*fac;even0[n]+=sb*fac
     pair[0,n]-=sa*sb*fac
    else:
     assert sa==sb==1
     cost+=2*w;pair[0,n]-=2*fac
 assert cost==int(re.search(r'def cutCost6 : Nat := (\d+)',s)[1])
 assert count==s.count('  .hyp ')+s.count('  .bnd ')+s.count('  .dbnd ')
 assert count==7959 or leaf!=0
 denom=2*sum(max(0,u) for u in mu)-max(0,mu[0])-max(0,mu[-1])-4*sum(w for j,w in lag)
 assert denom>0
 tr=(6*n-2)*sm[0]+2*sm[n]+12*sum((n-j)*sm[j] for j in range(1,n))
 penalty=sum((2 if j==0 else 3 if j==h else 6)*max(theta-l,0) for j,l in enumerate(lam))
 base=2*n*tr-n*n*(12*g0+g2+8*lam[0]+12*(2*sum(lam[1:h])+lam[h])+2*cost+4*penalty)-v*a
 def obj(u):return (base+12*n*n*u*(b-a*u))/(24*n*n*denom)
 floor=min(obj(lo),obj(hi))
 assert floor>=TARGET
 print('leaf',leaf,'range',lo,hi,'orbits',count,'endpoints',dec(obj(lo)),dec(obj(hi)),'variance',v,flush=True)
 scale=int(re.search(r'def S_nat : Nat := (\d+)',s)[1]);assert scale==48*n**4*2**40
 nrows=0
 for even,key in enumerate('oe'):
  dim=h+1+even;nrows+=dim
  mat=[[0]*dim for _ in range(dim)]
  mat[0][0]=48*n**4*(g2 if even else g0)
  def add(i,j,x):
   mat[i][j]+=x;mat[j][i]+=x
  for i in range(dim-1):
   if not even: u=48*n**3*t[i]+96*n*n*b*(2*i-n)
   elif i==h:u=96*n**3*dm[h]+48*n**4*s1
   else:u=96*n**3*(dm[n-i]+dm[i]+n*s1)
   add(0,1+i,u)
   for j in range(dim-1):
    if not even:x=768*a*(2*i-n)*(2*j-n)-96*n**3*(sm[abs(i-j)]-sm[n-i-j])
    elif i==j==h:x=48*n**3*(n*nu[h]-sm[0])
    elif h in (i,j):x=48*n**3*(n*(nu[i]+nu[j])-2*sm[abs(i-j)])
    else:x=96*n**3*(n*(nu[i]+nu[j])-sm[abs(i-j)]-sm[n-i-j])
    if i==j:
     x+=(48 if i==h else 96)*n**4*lam[i]
     x+=(4 if i==h else 8 if i else 16*even)*v*n*a
    mat[i+1][j+1]=x
  def proj(i):return min(i,n-i)+1,1 if even or i<h else -1 if i>h else 0
  for (i,j),amount in pair.items():
   r,rs=proj(i);c,cs=proj(j)
   if rs*cs:add(r,c,rs*cs*amount)
  for i,x in (even0 if even else odd0).items():
   r,rs=proj(i)
   if rs:add(0,r,rs*x)
  # Decode the centered factor entries, then ordinary dot products, no Kronecker arithmetic.
  L=[]
  fw,rv,sums=[chunks[k+'16_'+key] for k in ['pF','pR','uS']]
  assert len(fw)==len(rv)==len(sums)==dim
  for i,f in enumerate(fw):
   row=[(f>>(92*j))%2**92 for j in range(dim)]
   assert f.bit_length()<=92*dim and max(row)<2**41 and sum(row)==sums[i]
   assert sum(x<<(92*j) for j,x in enumerate(reversed(row)))==rv[i]
   L.append([x-2**40 for x in row])
  diag=[];off=[0]*dim
  for i,A in enumerate(L):
   for j in range(i+1):
    assert mat[i][j]==mat[j][i]
    e=mat[i][j]*2**76-scale*sum(x*y for x,y in zip(A,L[j]))
    if i==j:diag.append(e)
    else:off[i]+=abs(e);off[j]+=abs(e)
  assert all(x>y for x,y in zip(diag,off)),(leaf,key,min(x-y for x,y in zip(diag,off)))
  rel,r=min((F(x-y,x),i) for i,(x,y) in enumerate(zip(diag,off)))
  print('  ',key,dim,'min relative margin',dec(rel),'row',r,flush=True)
 return lo,hi,floor,nrows,count
if __name__=='__main__':
 prev=F(0);rows=cuts=0;bounds=[]
 for i in range(16):
  low,prev2,f,r,c=verify(i);assert low==prev;prev=prev2
  rows+=r;cuts+=c;bounds.append(f)
 assert prev==F(1,2)
 best=min(bounds)
 print('PASS 16 leaves, 32 matrices, rows',rows,'cut orbits',cuts)
 print('limiting leaf',bounds.index(best),'exact',best,'slack',dec(best-TARGET),'other minimum',dec(min(bounds[1:])))
 assert best==F(4017736094050463,10555311617942400)
 assert 380636426424486794 < best*10**18 < 380636426424486795
 print('10-place floor',math.floor(best*10**10))
