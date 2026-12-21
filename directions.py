"""Project a hypothetical violation away from integral directions.
Only inequalities checked here are exported. No tables of radii are inputs."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from tables import F, arb, low, high, require

def orbit(k,weights,H,rows,w):
    # A row is the set of positions with negative signs. Average over
    # permutations of all columns of each given coefficient.
    n=len(weights)
    W=sum(w)
    require(len(rows)==len(w) and min(w)>0 and 2*max(w)<=W)
    for r in rows:
        require(r<=set(range(n)) and sum(weights)-2*sum(weights[i] for i in r)>H)
    v=[W-2*sum(t for t,r in zip(w,rows) if i in r) for i in range(n)]
    if sum(x*x for x in v)>k*W*W:
        # Two complementary flip sets with at most k+1 common pluses.
        require(w==[1,1] and sum(x>0 for x in v)<=k+1)
    types=Counter(tuple(sum(weights[i]==a for i in r) for a in [1,2,3]) for r in rows)
    return min(Q(comb(weights.count(1),a)*comb(weights.count(2),b)*comb(weights.count(3),c),m)
               for (a,b,c),m in types.items())

def saving(k,g,f,u,H):
    d=[3]*g+[2]*f+[1]*u
    n=len(d)
    q=g*9+f*4+u
    if (g,f,u)==(0,0,k+4) and k!=2 or (k,g,f,u)==(3,0,6,3):
        # Flip 1 alone, or 1 and 8 in the nine-entry case.
        r={0} if n==k+4 else {0,7}
        require(sum(d)-2*sum(d[i] for i in r)>H and k>2)
        require(all(j-2*sum(i<j for i in r)<=min(j,k+4)-2 for j in range(1,n+1)))
        return Q(1,2)
    p=0
    if q==4*k and not g:p=4
    if (k,g,f,u)==(3,2,0,9):p=3
    if (k,g,f,u)==(3,1,3,6):p=2
    if p:
        rows=[set(range(f+g+i,n,p)) for i in range(p)]
        return orbit(k,d,H,rows,[1]*p)
    if (k,g,f,u)==(3,0,0,17) or (k,q,g)==(4,21,0) and f<=2:
        r=(sum(d)-H-2)//2
        rows=[set(range(f,f+r)),set(range(f+r,f+2*r)),set(),set(),set()]
        i=f+2*r
        counts=([3,1,1] if f==2 else [3,3,3] if u==21 else [2,2,2])
        for (a,b),c in zip([(2,3),(2,4),(3,4)],counts):
            for _ in range(c):
                rows[a].add(i);rows[b].add(i);i+=1
        for z in range(2,5):rows[z].update(range(i,n))
        if f==2:rows[4].add(0)
        return orbit(k,d,H,rows,[2,2,1,1,1])
    return Q(0)

def radii(k):
    C={2:Q(1,8),3:Q(1,16),4:Q(9,256)}[k]
    T=arb(k).sqrt()
    # candidate list (threes, twos, units, highest low score), followed
    # by ordinary directions with no special saving.
    special={2:[(0,0,8,2)],
      3:[(0,0,7,3),(0,0,12,4),(0,1,8,4),(2,0,9,7),(0,6,3,7),(1,1,14,7),(1,3,6,7),(0,0,17,5)],
      4:[(0,0,8,4)]+[(0,f,q-4*f,h) for f in range(3) for q,h in [(16,6),(21,7)]]}[k]
    more=[(0,f,q-4*f,None) for q in range(9,26) for f in range(4)
          if q-3*f>=9 and (0,f,q-4*f) not in [t[:3] for t in special]] if k>2 else []
    for g,f,u,h in special+more:
        d=[3]*g+[2]*f+[1]*u
        n=len(d)
        q=sum(x*x for x in d)
        tab=Counter({0:1})
        for a in d:
            tmp=Counter()
            for x,c in tab.items():
                tmp[x+a]+=c;tmp[x-a]+=c
            tab=tmp
        require(sum(tab.values())==2**n)
        best=161
        for H in ([h] if h is not None else [x for x in tab if 0<=x and x*x<k*q]):
            save=saving(k,g,f,u,H) if h is not None else 0
            slack=C-(sum(c for x,c in tab.items() if x>H)-save)/Q(2**n)
            if slack<=0:continue
            b=H/arb(q).sqrt()
            require(0<=b<T)
            def ok(den):
                p=1-arb(1)/(2*den)
                if not p*T>b:return False
                z=(T-p*b)/(2*(1-p*p)).sqrt()
                return (arb(159)/100)*z.erfc()<arb(slack.numerator)/slack.denominator
            if not ok(best-1):continue
            l,r=0,best-1
            while l+1<r:
                m=(l+r)//2
                if ok(m):r=m
                else:l=m
            require(ok(r))
            best=r
        if h is not None:require(best<=160)
        if best<=160:yield g,f,u,q,best

def write(k,fd):
    pi=arb.pi()
    P=6 if k==2 else 5
    data=list(radii(k))
    print(len(data),file=fd)
    for g,f,u,q,d in data:
        print(g,f,u,d,file=fd)
        for j in range(1,47):
            w=2*pi*j/(P*arb(k).sqrt())
            z=pi*arb(q).sqrt()
            for h in range(55,78,2):
                a=pi*h/100
                t=-abs(a.cos()).log()/(a*a)
                rho=arb(1)/2 if t>arb(1)/2 else t
                require(0<rho and (t>arb(1)/2 or t<arb(1)/2))
                print(min(F,high(F*(-rho*((w-z)*(w-z)+w*z/d)).exp())),file=fd)
    for h in range(55,78,2):
        for i in range(4):
            print(high(5*P*arb(k).sqrt()*(100*i-h)),low(5*P*arb(k).sqrt()*(100*i+h)),file=fd)
    return len(data)
