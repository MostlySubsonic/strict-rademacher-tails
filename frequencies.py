"""Cap-independent and capped necessary conditions for the two controls."""
from fractions import Fraction as Q
from flint import arb
from tables import require
def run():
    require(5/arb(3).sqrt()<arb.pi())
    for k,a,pairs in [(3,1710,[(138,4000)]),(4,2105,[(153,1874),(170,400),(268,226)])]:
        law=[(Q(x*x,10000),Q(p,10000)) for x,p in pairs]
        p=1-sum(y for x,y in law)
        law.insert(0,((1-sum(x*y for x,y in law))/p,p))
        def phi(t):
            return sum((t*(arb(x.numerator)/x.denominator).sqrt()).cos()*p.numerator/p.denominator for x,p in law)
        l=arb(a)/1000
        h=arb(a+1)/1000
        require(phi(l)>0 and phi(h)<0 and phi(3*l.union(h))<-arb(3)/10)
        require(phi(arb(5)/2)<-arb(1)/10)
        print('obstruction',k,'zero in',a,a+1,'/1000, triple frequency below -3/10',flush=True)
if __name__=='__main__':run()
