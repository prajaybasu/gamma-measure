"""Find disk witnesses; only integer shapes from the proposal search are used."""
import json
import math
import subprocess
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from sage.all import RealIntervalField

I = RealIntervalField(160)
pi = I.pi()
H0 = 10**6


def log(x):
    return I(x).log()

HERE = Path(__file__).resolve().parent
NUM, DEN = 208, 625  # 0.3328


@lru_cache(None)
def prefix(hexagonal):
    # The normalized covering radius of either centred lattice cell is <= 1.
    squares = sorted(x*x + y*y - hexagonal*x*y
                     for x in range(-12, 13) for y in range(-12, 13)
                     if 0 < x*x + y*y - hexagonal*x*y <= 64)
    values = [(I(0), I(0), I(0))]
    for square in squares:
        length = I(square).sqrt()
        a, b, c = values[-1]
        values.append((a + length.log(), b + 1/length, c + I(1)/square))
    return values


def tail(hexagonal, n):
    values = prefix(hexagonal)
    n0 = len(values)-1
    if n <= n0:
        return values[n]
    area = I(3).sqrt()/2 if hexagonal else I(1)
    c = area/pi
    switch = 81/c-1
    stop = I(n).min(switch).max(n0)
    bridge = stop-n0
    a, b, h = values[-1]
    a += bridge*log(8)
    b += bridge/8
    h += bridge/64
    if n <= switch.lower():
        return a, b, h
    def integrals(index):
        u = (c*(index+1)).sqrt()
        v = u-1
        return (((u*u-1)*v.log()-u*u/2-u)/c,
                2*(u+v.log())/c, 2*(v.log()-1/v)/c)
    start, end = integrals(stop), integrals(I(n))
    return tuple(x + e - s for x, e, s in zip((a,b,h),end,start))


def degree_cells():
    """Contiguous degree cells with upper endpoint at most the search limit."""
    lo = 1
    while True:
        hi = lo * 105 // 100
        if hi > 6 * 10**11:
            return
        yield lo, hi
        lo = hi + 1


def propose(geo, d, params):
    # Ordinary arithmetic here ranks proposals only. No floating-point
    # estimate, endpoint or slope from this function enters the certificate.
    scale, aspect, vertical, r10, l10 = params
    M = 2*(scale*math.isqrt(d)//2)+1
    W = 2*(M*aspect//20)+1
    if W<M or W>200000000:
        return math.inf, None
    b = M*vertical
    area = math.sqrt(3)/2 if geo else 1
    lam,R = l10/10,r10/10
    h = min(1,area*M/W)
    angle = math.asin(h)
    mass = 2*(angle+h*math.sqrt(1-h*h))
    n = mass*(W/2)**2/area
    rms = (W/2)*math.sqrt((angle+math.sin(2*angle)/3-math.sin(4*angle)/12)/mass)
    radius = W/2+1
    a = rms/radius
    gain = n*(math.log(lam)-math.log1p(a*a)/2-a*a/(2*lam**4*(1-1/lam**2)))
    def radial(rad):
        return n*(math.log(math.hypot(rad,rms)/math.sqrt(area*n/math.pi))+.5)
    grav = max(radial(radius),radial(radius*lam)-gain)+10*math.sqrt(n)
    u = R*M/(b+1)
    v,q = 4*u*b/M,1/(R-1)
    cost = d*(v+q)*(math.log(4)+1.03883*(1+math.log(b)))+d*(1+q)*u*.25
    growth = 2*u*(math.log(8)+math.pi*(lam*radius+1)**2/(2*area))
    room = gain-cost-growth
    if room<=0:
        return math.inf,None
    tau = max(1,math.ceil(1.02*d*(1+q)*b/room))
    size = tau*(cost+d*(1+q)*b/tau+grav+2*u*(4+math.pi*(radius+1)**2/(2*area))+6*v+5)
    return size, (M,W,b,r10,l10,tau)


def choose(geo,d):
    config = (30,15,100,18,42)
    best = propose(geo,d,config)
    for _ in range(3):
        for axis,values in enumerate(((12,16,20,24,28,32,40,48,60,80),
                                     (10,11,12,14,16,18,20,24,30,40,50,60),
                                     (30,45,60,80,100,130,170,220,300),
                                     (13,15,17,19,21,24,27),
                                     (26,32,38,42,47,52,60,70))):
            for option in values:
                test = config[:axis]+(option,)+config[axis+1:]
                cand = propose(geo,d,test)
                if cand[0] < best[0]:
                    config,best = test,cand
    if best[1] is None:
        raise ArithmeticError("no proposed shape")
    return best[1]


def certify(geo,d,shape,n,moment,first):
    M,W,b,r10,l10,tau = shape
    area = I(3).sqrt()/2 if geo else I(1)
    omega = (I(1)/3).gamma()**3/(2*pi) if geo else (I(1)/4).gamma()**2/(8*pi).sqrt()
    inner = I(W)/2+1
    outer = inner*l10/10
    rms = (I(moment)/(36*n)).sqrt()
    centroid = I(first)*(I(3).sqrt() if geo else I(1))/(6*n)
    radius = I(W)/2
    t = inner/outer**2
    norm = (inner**2+rms**2+2*inner*centroid).sqrt()
    gain = n*((outer/norm).log()-t*centroid-t**2*rms**2/(2*(1-t*radius)))
    L,i1,i2 = tail(geo,n-1)
    def radial(rad):
        spread = n*(rad**2+rms**2+2*rad*centroid)/(n-1)
        return (n-1)*spread.log()/2+(omega*(rad+radius)).log()-L
    grav = radial(inner).max(radial(outer)-gain)+i1/2+i2/4
    q = I(10)/(r10-10)
    ell = log(4)+I(103883)/100000*(1+log(b))
    lx = I(0) if geo else log(I(5)/4)
    K = M+4
    for _ in range(200):
        x = H0*tau
        u = I(r10)*M/(10*(b+1))+I(1)/x
        v = (4*u*b+I(3*b)/x)/M+I(1)/x
        col = u*lx+b*log(3*K)/x+I(b)/tau
        rho = log(4)+u*lx+b*log(4*K)/x
        cost = (d*((1+q)*col+(v+q)*ell) + q*rho +
                (1+q)*(d+1)*((u*x+1)*(b+1)).log()/(2*x))
        def sigma(rad):
            return log(8)+pi*(rad+1/omega)**2/(2*area)
        growth = (2*u+I(b)/x)*sigma(outer)+u*log(3)+b*(1+2*omega*outer).log()/x
        if gain>growth+cost+log(3)/x:
            break
        tau = tau*105//100+1
    else:
        raise ArithmeticError("no finite-height contraction")
    err = ((2*u+I(b)/x)*sigma(inner)+u*lx+v*log(64)
           +(log(I(8)/7)+log(b)+b*log(4*K))/x)
    budget = cost+err+grav.max(0)+log(2*n*x*x)/x+3
    S = int(((tau+I(1)/H0)*budget).upper().ceil())+10
    return [M,W,b,r10,l10,tau,S,n,moment,first]


def consider(D,K,c,best):
    U = K+(10*K+20+H0-1)//H0
    den = NUM*D-DEN*c*K
    if den>0:
        m = DEN*(U*D+1)//den+1
        J = U*D+c*K*m+1
        if best is None or J < best[0]:
            return J,m,D
    return best


def main():
    start = monotonic()
    output = {}
    with TemporaryDirectory() as tmp:
        executable = Path(tmp)/"disk_rows"
        subprocess.run(["c++","-std=c++17","-O3",str(HERE/"disk_rows.cpp"),"-o",str(executable)],check=True)
        with subprocess.Popen([executable],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as counter:
            for geo,(name,c) in enumerate((("quarter",4),("third",3))):
                K, best, rows = 0, None, []
                for lo, d in degree_cells():
                    shape = choose(geo,d)
                    M,W = shape[:2]
                    counter.stdin.write(f"{geo} {M} {W}\n")
                    counter.stdin.flush()
                    n,moment,first = map(int,counter.stdout.readline().split())
                    row = certify(geo,d,shape,n,moment,first)
                    rows.append([lo,d,*row])
                    K = max(K,(row[6]+lo-1)//lo)
                    best = consider(d,K,c,best)
                if best is None:
                    raise ArithmeticError(f"no feasible degree cutoff for {name}")
                J,m,D = best
                output[name] = dict(D=D,m=m,mu=J,H0=H0,cells=[r for r in rows if r[1]<=D])
                print(name,"disk",best,flush=True)
            counter.stdin.close()
            if counter.wait()!=0:
                raise RuntimeError("disk count error")
    target = HERE/"disk-certificate.json"
    part = target.with_suffix(".tmp")
    part.write_text(json.dumps(output,separators=(",",":"))+"\n")
    part.replace(target)
    print(f"generation seconds: {monotonic()-start:.2f}")


if __name__=="__main__":
    main()
