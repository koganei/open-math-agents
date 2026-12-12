from math import gcd
from collections import Counter
def primes(n):
 t=list(range(n+1))
 for i in range(2,int(n**.5)+1):
  if t[i]!=i:continue
  for j in range(i*i,n+1,i):
   t[j]=i
 return t
def fac(t,n):
 while n>1:
  p=t[n];u=p;n//=p
  while n%p==0:u*=p;n//=p
  yield p,u
def survey(N):
 t=primes(2*N+1);counts=Counter();bad=[]
 for m in range(2,N+1):
  v=list(fac(t,2*m-1))
  if len(v)==1:counts['primepower']+=1;continue
  C=[1]
  for p,u in v:C+=[x*u for x in C]
  C=[a for a in C if 1<a and a*a<2*m-1]
  P=list(fac(t,m))
  for p,u in P:
   C=[a for a in C if pow(a,2*gcd(m,p-1),p)==1]
  if C:
   bad.append((m,C))
   counts['residual']+=1
  elif t[m]==m:counts['prime_m']+=1
  else:counts['other_excluded']+=1
 print(N,counts)
 print(bad[:14])
for n in [1000,10000,100000,1000000]:survey(n)
