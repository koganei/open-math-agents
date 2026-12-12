"""Screen complete rows using polynomial gcd over F_p, independent of Lean."""
from functools import lru_cache
from math import comb, factorial, isqrt
from sys import argv
from time import monotonic
from flint import fmpz_poly,nmod_poly
@lru_cache(None)
def even_low(s):
 # s! F(s,b+2s+1,b), in x=b+s+1, is even
 x=fmpz_poly([0,1])
 low=[fmpz_poly([1])]
 for i in range(s):low.append(low[-1]*(x-s-i-1))
 high=fmpz_poly([1]);f=fmpz_poly()
 for j in range(s+1):
  f+=(-1)**j*comb(s,j)**3*high*low[s-j]
  high*=x+s+j+1
 assert all(int(f[i])==0 for i in range(1,s+1,2))
 assert f.degree()<=s
 return [int(z) for z in f.coeffs()[::2]]
def ok(p,s):
 g=nmod_poly([c%p for c in even_low(s)],p)
 if int(g[0])==0:return False
 if g.degree()==0:return True
 x=nmod_poly([0,1],p)
 h=x.pow_mod((p-1)//2,g)-1
 return g.gcd(h).degree()==0
def sieve(n):
 prime=bytearray([1])*(n+1);prime[:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if prime[p]:prime[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
 return prime
if __name__=='__main__':
 N=int(argv[1])
 t=monotonic();ps=sieve(N);lo=[];bad=[];tests=0;maxgap=0
 with open(str(N)+'.pairs','w')as out:
  for k in range(3,N+1):
   if ps[k] and k>=5:lo.append(k)
   for p in reversed(lo):
    s=k-p
    if p<2*s+1: break
    tests+=1
    if ok(p,s):
     print(k,p,file=out)
     if s>maxgap:maxgap=s;print(f'max gap {s}, k={k}, p={p}',flush=True)
     break
   else:p=0
   if p==0 or p<2*(k-p)+1:bad.append(k)
   if k%50000==0:print(k,round(monotonic()-t,2),'seconds,',tests,'tests',bad,flush=True)
 print('uncovered',bad)
 print('elapsed',round(monotonic()-t,2),'seconds,',tests,'tests')
