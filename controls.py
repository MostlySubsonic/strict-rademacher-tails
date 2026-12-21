from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
def need(b):
    if not b:raise ValueError('negative control failed')
def exact(a,k):
    q=sum(x*x for x in a)
    s=[sum(x*y for x,y in zip(a,e)) for e in product((-1,1),repeat=len(a))]
    return sum(x>0 and x*x>k*q for x in s),sum(x>0 and x*x==k*q for x in s)
def run():
    for k,n,h in ((2,3,1),(3,4,1),(4,8,9)):
        need(exact([1]*n,k)[0]==h)
        need(exact([1]*k,k)==(0,1))
    need(exact([1]*8,2)==(9,28))
    need(exact([3]+[2]*8,Q(117,50)**2)==(9,0))
    for n in range(1,256):
        t=sum(comb(n,j) for j in range((n+1)//2) if (50*(n-2*j))**2>=117**2*n)
        need(64*t<=2**n)
    need((Q(117,50)**2*256-1)/(2*257)>Q(27,10))
    need(sum(Q(27,10)**k/factorial(k) for k in range(10))>14)
    need(Q(4,5)*(Q(50,117)+Q(1,16)+Q(50,117*256))/28<Q(1,64))
    y=[Q(9,4),Q(49,16),Q(289,64),Q(715,3008)]; p=[Q(j,64) for j in [8,4,5,47]]
    need(sum(p)==sum(x*t for x,t in zip(y,p))==1)
    need(sum(x*x*t for x,t in zip(y,p))==Q(8789401,3080192)<3 and max(y)<5)
    need([sum(t/2 for x,t in zip(y,p) if x>k) for k in (2,3,4)]==[Q(j,128) for j in (17,9,5)])
    need(3**2>2 and (16*7-9-50)**2>30**2*2 and 16*7>9+50)
    need(Q(1,8)+Q(1,256)==Q(33,256)>Q(1,8))
    print('controls OK: atoms, lower witnesses, moments, adaptive branches, Edelman test')
