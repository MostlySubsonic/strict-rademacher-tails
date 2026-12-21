"""Finite controls on the scalar relaxation in the second study."""
from math import comb,prod
from fractions import Fraction as Q
from flint import arb
from tables import require
TABLE=[(100,1540,350),(250,1630,340),(250,1720,300),(250,1850,230),(250,2000,210)]
def root(x):
    return (arb(x.numerator)/x.denominator).sqrt()
def gaussian(x):
    return arb(159)/100*(x/arb(2).sqrt()).erfc()
def enough(s,c):
    # Check c <= each of the upper prices U(sqrt(s)), using the left limit.
    require(gaussian(root(max(s,Q(0))))>arb(c.numerator)/c.denominator)
    require(c<=Q(1,8) if s>2 else c<=Q(1,4) if s>1 else c<=Q(1,2))
def run():
    for k,raw in [(3,[(138,4000)]),(4,[(153,1874),(170,400),(268,226)])]:
        atoms=[(Q(x,100)**2,Q(p,10000)) for x,p in raw]
        p=1-sum(y for x,y in atoms)
        small=(1-sum(x*y for x,y in atoms))/p
        atoms.insert(0,(small,p))
        require(0<small<1 and atoms==sorted(atoms))
        require(sum(x*y for x,y in atoms)==1 and max(x for x,y in atoms)<9)
        for j in range(2,5):
            require(sum(x**j*y for x,y in atoms)<=prod(range(1,2*j,2)))
        def mass(s,strict=False):
            return sum((p/2 for x,p in atoms if x>s or (not strict and x==s)),Q(0))
        for a,b,c in [(1,7,32),(1,5,29),(1,3,24),(2,3,16),(1,1,14)]:
            require(mass(Q(a,b))>=Q(c,128))
        for a,h,c in TABLE:
            require(mass(Q(h,1000)**2,True)<=Q(c,1000)*mass(Q(a,1000)**2))
        for g2,_ in atoms:
            enough(g2,mass(g2))
            # Last lower atom passed by r. Round its square root down
            # to a certified rational, so q is bounded from above.
            for r2 in [Q(0)]+[x for x,y in atoms if x<g2]:
                from math import isqrt
                r=isqrt(r2.numerator*10**12//r2.denominator)
                g=isqrt(g2.numerator*10**12//g2.denominator)
                q=(g2-Q(r*g,10**12)-1)/(1+r2/4)
                enough(q,mass(g2)/(2*mass(r2,True)))
        m=k+4
        wins=Q(0)
        for j in range(m+1):
            for s,p in atoms:
                for sign in [-1,1]:
                    y=m-2*j+sign*root(s*(11-m))-arb(11*k).sqrt()
                    require(y>0 or y<0)
                    if y>0:wins+=comb(m,j)*p/2
        require(wins==({3:Q(41,5),4:Q(45039,5000)}[k])>m+1)
        print('scalar obstruction',k,'small squared',small,'wins',wins,'budget',m+1,flush=True)
if __name__=='__main__':run()
