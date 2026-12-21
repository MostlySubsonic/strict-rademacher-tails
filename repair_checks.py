"""Exact controls for the two hypotheses and documentation checks.
No floating point or appeal to the truth of an endpoint bound."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
import re

def check(ok, message):
    if not ok: raise ValueError(message)

def separation():
    # k=2, d = eight ones, high cutoff 2. Four disjoint minus pairs.
    high=sum(comb(8,i) for i in range(9) if 8-2*i>2)
    actual=sum(comb(8,i) for i in range(9) if 8-2*i>0 and (8-2*i)**2>2*8)
    save=Q(comb(8,2),4)
    delta=Q(1,8)-(high-save)/256
    check(8*Q(1,2)**2==2 and high==37 and actual==9 and
          actual<=high-save and delta==Q(1,128),'high rows')
    # p0=29/30, b=1/sqrt(2). Mills' upper bound, pi>3, and
    # a lower polynomial for exp certify B(z)<delta without Arb.
    p=1-Q(1,30)
    z2=(2-p)**2/(2*(1-p*p))
    e=sum((z2/2)**j/factorial(j) for j in range(11))
    check(2*p>1 and z2==Q(961,118) and
          Q(159,50)**2 < delta**2 * 6*z2 * e**2,'radius')
    # At harmonic 12 with P=6, W=pi*sqrt(8), the deviation is
    # identically zero for a=u. The claimed exponent includes 8*pi^2/15.
    check((2*12)**2==6**2*2*8 and Q(8,15)>0,'phase alignment')
    print('Equation (5) holds at the reference data. Alignment defeats the unseparated cap.')

def partition():
    # With p=f=j=1 the one flipped row has zero head score.
    # Count the strict tail hits on the remaining equal signs.
    for a,n,d in [(5,14,8),(16,113,25)]:
        check(2*a*a+n==d*d and (2*a+1)**2<2*d*d,'unit list and stopping')
        wins=sum(comb(n,i) for i in range(n+1)
                 if n-2*i>0 and (n-2*i)**2>2*d*d)
        check(wins>0 and 1+(1-2)**2==2,'one-group counterexample')
        print('p=1 invalid cap 0, actual row probability',Q(wins,2**n))
    # Check every parameter choice of the general partition loop against
    # the real squared norm and uniform weight test. Includes rejected cases.
    count=passing=0
    for k in [2,3,4]:
        for m in range(k,15):
            for f in range(3):
                for j in range(1,4):
                    p=(m-f)//j
                    count+=1
                    code=(p>=3 and p*j==m-f and f*p+j*(p-2)**2<=k*p)
                    exact=(p>2 and m==f+p*j and Q(1,p)<=Q(1,2) and
                           f+p*j*(1-Q(2,p))**2<=k)
                    check(code==exact,'partition test')
                    if exact:
                        passing+=1
                        # Each j-set occurs equally often as a block.
                        how=factorial(p*j)//(factorial(j)**p)
                        per=factorial((p-1)*j)//(factorial(j)**(p-1))
                        check(comb(p*j,j)*per==how,'partition count')
    print('Partition parameter tuples',count,'eligible in general loop',passing)

def documents():
    r=Path(__file__).resolve().parent
    paper=(r/'paper/Strict-Tails-v2.2.tex').read_text()
    sections=re.findall(r'\\section\{([^{}]+)\}',paper)
    check(sections==['The result','Stopping with a shifted head',
          'A central interval and leading sums','Paying for gains on the same remaining signs',
          'From sign patterns to Fourier bounds','Exhaustion of the remaining region',
          'Verification and scope'],'article sections')
    claims=(r/'claims.md').read_text()
    check(not re.search(r'`+\d',claims) and
          all(x in claims for x in ['§1','§§1–2','§3','§4','§5','§6','§§1–7']),'section references')
    check(paper.count(r'\newcommand{\bd}{B}')==1 and r'\bd(z)' in paper and
          paper.count(r'P_c(\theta)')==1 and r'B(\theta)' not in paper,'notation')
    check(r'\|a-u\|_2^2\ge 1/D' in paper and r'$p\ge2$' in paper,'hypotheses')
    print('Article section order, registry references, two symbols and hypotheses checked.')

def run():
    separation()
    partition()
    documents()
if __name__=='__main__':run()
