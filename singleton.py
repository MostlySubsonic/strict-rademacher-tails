"""Exhaustion of sorted standardized singleton losses. No floating estimates."""
from math import comb,isqrt
from functools import cache
from collections import Counter
from fractions import Fraction as Q
from tables import require, arb, high, F
D=2**18
@cache
def tail(n,d):
    i=min(10000,isqrt(n*10**6//d))
    c=F//2 if n<d else F//4 if n<2*d else F//8 if n<3*d else F//16 if n<4*d else F*9//256
    return min(c,high(F*arb(159)/100*(arb(i)/1000/arb(2).sqrt()).erfc()))
@cache
def upper(x):
    require(x>=0)
    return tail(x*x,D*D)
@cache
def loss(x):
    if x==0:return F//2
    for a,b,p in [(1,7,32),(1,5,29),(1,3,24),(2,3,16),(1,1,14)]:
        if b*x*x<=D*D*a:return p*(F//128)
    return 0
def bounds(l,r,k):
    n=len(l)
    lo=sum(l)
    sq=[x*x for x in l]
    R=4*D*D+sum(sq)
    vals=Counter()
    for i in range(n):
        for j in range(i):
            g=max((isqrt((k-2)*(R-sq[i]-sq[j]))+lo-l[i]-l[j])//2,(isqrt(k*R)+lo-l[i]-l[j]-r[i]-r[j])//2)
            b=upper(g)
            if j<n-2 or k==4:b=min(b,F//8)
            vals[g,b]+=1
    high=Counter()
    H=(isqrt(k*R)+lo)//2
    for j in range(3,n+1):high[(j-1)*H-sum(l[-j:])]+=comb(n,j)
    return vals,high

def prices(vals,high,r):
    b=sum(c*upper(x) for x,c in high.items())
    w=sum(loss(t) for t in r)
    if b+sum(c*y for (x,y),c in vals.items())<=w:return 'direct'

    allp=sorted([(x,y) for (x,y),c in vals.items() for _ in range(c)])
    if len(r)==7:
        sv=sum(y for x,y in allp)
        # intersecting family of bad edges
        cost=sum(min(y,F//16) for x,y in allp)+sum(sorted([max(0,y-F//16) for x,y in allp],reverse=True)[:6])
        if cost+b<=w:return 'intersect'
        for i,(x,y) in enumerate(allp[2:],2):
            if y>F//16:continue
            if y<F//20:break
            a=allp[0][0];t=r[0]
            if t>0 and t<a and (x+2*a+t)**2>=2*(2*(a+t)**2+(x+t)**2+4*D**2):
                if b+sv-sum(b0 for a0,b0 in [allp[0],allp[1],allp[i]])<=w-loss(t):return 'attach'
    rows=high.copy()
    for (x,_),c in vals.items():rows[x]+=c
    require(min(rows)>=0)
    for j,t in enumerate(r):
        if t>min(rows):break
        s=0
        for x,c in sorted(rows.items()):
            s+=c*min(F,2*tail(4*max(0,x*(x-t)-D*D),4*D*D+t*t))
            if s>(j+1)*F:break
        else:return 'passage'
def check(k):
    stats=Counter()
    def visit(l,r,d):
        kind=prices(*bounds(l,r,k),r)
        if kind is not None:
            stats[kind]+=1;return
        require(d<32)
        i=max(range(len(l)),key=lambda j:Q(r[j]-l[j],D+l[j]))
        a,b=l[i],r[i]
        p=l.index(a);n=l.count(a)
        mid=(a+b)//2
        require(a<mid<b and all(x==b for x in r[p:p+n]))
        stats['split']+=1
        for t in range(n+1):
            visit(l[:p+t]+[mid]*(n-t)+l[p+n:],r[:p]+[mid]*t+r[p+t:],d+1)
    visit([0]*(k+4),[64*D]*(k+4),0)
    print('singleton',k,stats,flush=True)
    return dict(stats)
