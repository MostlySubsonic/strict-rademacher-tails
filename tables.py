from flint import arb,ctx
ctx.prec=160
def require(ok):
    if not ok: raise ValueError("invalid constant enclosure")
F=10**9
def low(x):return int(x.lower().floor().unique_fmpz())
def high(x):return -low(-x)
def write(k,fd):
    def out(*a): print(*a,file=fd)
    pi=arb.pi()
    require(k in (2,3,4))
    require(2*arb(318)/100*arb(1).erfc()>1)
    require(512*arb(159)/100*(arb(4)/arb(2).sqrt()).erfc()<1)
    require(30**2*105<(arb(23)/2).exp())
    require((2*arb(k).sqrt()*1000/73-1)/k>=13)
    require(2*(-arb(48)/2).exp()*F<1)
    for j in range(1,47):
        t=2*pi*j/((6000 if k==2 else 5000)*arb(k).sqrt())
        require(0<t<arb(1)/25)
        for i in [-850,-620,-550,-520,-505,-500,-470,-360,-260,-180,-130,-90,-60,-40,-25,-15,-8,-4,0,4,8,15,25,40,60,90,130,200,300,500,1000]:
            out(low(t*t*F*i/1000))
        out(high(-F*10**6*t*t/2))
        for x in range(181):
            c=(x*t).cos()
            if not abs(c)>0:
                require(k==4 and x*j%5000==2500 and abs(c)<arb(-10).exp())
            if c>0:require(x*t<pi/2 or x*t>pi)
            else:require(x*t>pi/2 or (k==4 and x*j%5000==2500))
            if k!=4:require(x*t>pi or x*t<pi)
            out(low(F*abs(c).log()) if x*t<pi/2 else 0, high(F*abs(c).log()) if abs(c)>0 else -10**10, int(x*t>=pi) if k!=4 else int(x*j>=5000), int(x*t<pi/2))
        for a in range(95,1000):
            b=a+1
            l=(t*a).cos()
            r=(t*b).cos()
            if l*r>0:
                u=t*(a+b)/2
                g=F*abs(u.cos()).log()
                q=-F*u.tan()/(2*u)
                out(int(l<0),low(F*abs(l).log()),low(F*abs(r).log()),high(g+q*((t*a)**2-u*u)),high(g+q*((t*b)**2-u*u)))
            else:
                require(l*r<0 or (k==4 and any((x*j)%5000==2500 for x in (a,b))))
                h=high(F*t.log())
                out(2,0,0,h,h)
    for i in range(10001):out(high(F*arb(159)/100*(i/(arb(2).sqrt()*1000)).erfc()))
    for n,d in [(32000,1000),(1000,10**6)]:
        for i in range(n+1):out(low(F*(-arb(i)/d).exp()),high(F*(-arb(i)/d).exp()))
    for i in range(12000):
        x=10**7*(arb(i)/6000).cos_pi()
        out(low(x),high(x))
    require(pi*pi<arb(987)/100)
    require(F*(-arb(32)).exp()<1)
