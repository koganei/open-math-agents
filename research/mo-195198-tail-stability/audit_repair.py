"""Independent rational checks of the repair, coverage and transfer in the note."""
from fractions import Fraction as F
from random import Random
from math import gcd
from functools import reduce
from collections import defaultdict
from certificate import cells, diff, width, compare

RAYS = dict(cells())
UNIT = [tuple(int(i==j) for i in range(6)) for j in range(6)]

def sum_abs(v):
    return sum(map(abs,v))

def tails(d):
    result=[0]*len(d)
    acc=F(0)
    for i in reversed(range(len(d))):
        acc+=d[i]
        result[i]=acc
    return result

def group_tail(v):
    """Layer decomposition for three nonnegative tail coordinates."""
    assert len(v)==4 and min(v)>=0
    levels=sorted(set([0]+v[:3]))
    coeff=defaultdict(F)
    for l,h in zip(levels,levels[1:]):
        a=0
        while a<3:
            if v[a]<h:
                a+=1
                continue
            b=a+1
            while b<3 and v[b]>=h:
                b+=1
            ray=(0,0)+tuple(int(a<=t<b) for t in range(3))+(0,)
            coeff[ray]+=h-l
            a=b
    if v[3]:
        coeff[UNIT[5]]+=v[3]
    return coeff

def crossing(X,Y,idx,den):
    out=defaultdict(F)
    for a,l in X.items():
        for b,r in Y.items():
            h,k=diff(a)[idx],diff(b)[idx]
            assert h*k<0
            raw=tuple(abs(k)*i+abs(h)*j for i,j in zip(a,b))
            g=abs(reduce(gcd,raw))
            out[tuple(i//g for i in raw)]+=F(l*r*g,den)
    return out

def combine(a,b,la=1,lb=1):
    v=defaultdict(F)
    for k,l in a.items():
        v[k]+=la*l
    for k,l in b.items():
        v[k]+=lb*l
    return {k:l for k,l in v.items() if l}

def decompose(v):
    x,z,*t=v
    assert min(x,z)>=0 and (min(t)>=0 or max(t)<=0)
    X={k:a for k,a in zip(UNIT[:2],(x,z)) if a}
    a=[abs(c) for c in t]
    tag=''.join('+' if l>=r else '-' for l,r in zip(a[:2],a[1:3]))
    Y=group_tail(a)
    target=v
    if max(t)<=0:
        name='A'+tag
        coeff=combine(X,{tuple(-x for x in k):l for k,l in Y.items()})
    elif diff(v)[2]<=0:
        name='C'+tag
        ax=5*x+2*z
        by=sum(a)
        coeff=combine(crossing(X,Y,2,by),Y,1,1-F(ax,by))
    else:
        target=(x,z,t[0],0,0,sum(t[1:]))
        Y={k:l for k,l in [(UNIT[2],t[0]),(UNIT[5],sum(t[1:]))] if l}
        a4,b4=2*x+z,sum(t)+t[0]
        if diff(v)[3]<=0:
            name='O'
            coeff=combine(crossing(X,Y,3,a4),X,1,1-F(b4,a4))
        else:
            name='B'
            t4,t3=F(a4,b4),F(5*x+2*z,sum(t))
            assert 0<t4<1<t3
            low,high=crossing(X,Y,3,b4),crossing(X,Y,2,sum(t))
            coeff=combine(low,high,(t3-1)/(t3-t4),(1-t4)/(t3-t4))
    assert all(l>=0 and k in RAYS[name] for k,l in coeff.items())
    actual=tuple(sum(l*k[j] for k,l in coeff.items()) for j in range(6))
    assert actual==tuple(target) and width(v)==width(target)
    assert width(v)<=sum(width(k)*l for k,l in coeff.items())
    return name,coeff

def audit_repair(p,q):
    total=sum(p)+sum(q)
    p=[F(i,total) for i in p]
    q=[F(i,total) for i in q]
    if p[1]>q[1]:
        p,q=q,p
    D=[];H=[]
    for n in range(1,5):
        dn,hn=compare(n,p,q)
        D.append(dn);H.append(hn)
    eps=max(map(abs,H))
    d=[a-b for a,b in zip(p,q)]
    f=tails(d);rho=f[0];m=sum(f);x=d[0];y=-d[1]
    xp=min(max(x,0),y/4)
    delta=xp-x
    assert abs(delta)<=13*eps
    pos=sum(max(t,0) for t in f[4:])
    neg=sum(max(-t,0) for t in f[4:])
    kappa=min(pos,neg)
    r=[max(t,0) if pos>=neg else min(t,0) for t in f[4:]]
    fp=[0,-xp,y-xp,2*xp-y-sum(r)]+r
    assert sum(fp)==0
    e=[b-a for a,b in zip(f,fp)];U=sum(e[4:])
    dp=[a-b for a,b in zip(fp,fp[1:]+[0])]
    dd=[b-a for a,b in zip(d,dp)]
    assert dd[:4]==[delta,0,m-4*rho-3*delta+U,-m+3*rho+2*delta-U-e[4]]
    assert sum_abs(e[4:])==kappa and sum_abs(dd[4:])<=2*kappa-abs(e[4])
    E=sum_abs(dd);S=1+E
    assert E<=6*abs(delta)+2*abs(m)+7*abs(rho)+4*kappa<=85*eps+2*abs(m)+4*kappa
    assert sum_abs(f)<=sum_abs(fp)+6*abs(rho)+4*abs(delta)+abs(m)+2*kappa
    pp=[a+max(b,0) for a,b in zip(p,dd)]
    qq=[a+max(-b,0) for a,b in zip(q,dd)]
    assert sum(pp)+sum(qq)==S
    v=(xp,y-4*xp,-fp[4],-fp[5],-fp[6],-sum(fp[7:]))
    assert width(v)==sum_abs(fp)
    name,coeff=decompose(v)
    bins=5 if name[0] in 'OB' else 7
    def coarse(l):return l[:bins-1]+[sum(l[bins-1:])]
    pco,qco=coarse(pp),coarse(qq)
    for i in range(bins):
        sym=min(pco[i],qco[i])
        for side,observed in [(1,pco[i]),(-1,qco[i])]:
            assert sym+sum(l*max(0,side*coarse(list(diff(k)))[i]) for k,l in coeff.items())==observed
    dp3=compare(3,pp,qq)[0]
    dp4=compare(4,pp,qq)[0]
    assert abs(dp3-D[2])<=5*E*S**4 and abs(dp4-D[3])<=7*E*S**6
    P,deg=(S**2*dp3-3*dp4,7) if name[0]=='A' else (dp4,7) if name[0]=='C' else (dp3,5)
    L=sum(width(k)*l for k,l in coeff.items())
    assert width(v)<=L<=100*P/S**(deg-1)<=400*eps+2600*E
    assert sum_abs(f)<=222000*eps+5300*abs(m)+10500*kappa
    return name

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    rng=Random(358195198)
    seen=set()
    for i in range(4000):
        v=[F(rng.randrange(21)) for _ in range(6)]
        if i%3==0:
            v[2:]=[-c for c in v[2:]]
        if i%7==0:
            v[:2]=[x*8 for x in v[:2]]
        cost=1 if i%4<2 else 8
        v[2:]=[x*cost for x in v[2:]]
        seen.add(decompose(tuple(v))[0])
    assert seen==set(RAYS)
    print('4,000 rational cone decompositions covered all ten cells.')
    seen=set()
    for i in range(320):
        n=[7,8,10,17,31,101][i%6]
        p,q=[0]*n,[0]*n
        for side in (p,q):
            for _ in range(1+i%18):
                side[rng.randrange(n)]+=rng.randrange(1,41)
        if i%4==0:
            q=p[:]
        if i%9==0:
            p[0]+=50;p[1]+=20
        seen.add(audit_repair(p,q))
    print('320 laws passed the clipping, tail repair, ray realization, perturbation and final bound.')
    print('Repaired laws visited: '+' '.join(sorted(seen)))

