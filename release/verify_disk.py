"""Verify the disk certificate using 224-bit directed intervals."""
import json
import subprocess
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from sage.all import RealIntervalField

HERE = Path(__file__).resolve().parent
F = RealIntervalField(224)
pi = F.pi()
H0 = 10**6
log = lambda x: F(x).log()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@lru_cache(None)
def radii(hexagonal):
    squares = [i*i+j*j-i*j*hexagonal for i in range(-16,17) for j in range(-16,17)]
    return [F(x).sqrt() for x in sorted(x for x in squares if 1 <= x <= 64)]


def sums(n, hexagonal, area):
    lengths = radii(hexagonal)
    cut = min(n,len(lengths))
    totals = [sum((fn(r) for r in lengths[:cut]), F(0)) for fn in
              (lambda r:r.log(),lambda r:1/r,lambda r:1/r**2)]
    if cut == n:
        return totals
    # Centred cells have radius <= sqrt(3)/2. Use a different covering
    # constant from the generator and integrate in the radius variable.
    cover = F(9)/10
    invc = pi/area
    cross = (8+cover)**2*invc-1
    middle = cross.max(cut).min(n)
    bridge = middle-cut
    totals[0] += bridge*log(8)
    totals[1] += bridge/8
    totals[2] += bridge/64
    if n <= cross.lower():
        return totals
    start = ((middle+1)/invc).sqrt()-cover
    end = ((n+1)/invc).sqrt()-cover
    # dx = 2 pi (v+cover) dv / area.
    def log_integral(v):
        return v**2*(v.log()/2-F(1)/4)+cover*v*(v.log()-1)
    totals[0] += 2*invc*(log_integral(end)-log_integral(start))
    totals[1] += 2*invc*(end-start+cover*(end/start).log())
    totals[2] += 2*invc*((end/start).log()+cover*(1/start-1/end))
    return totals


def base_sigma_abs(hexagonal, omega):
    """Enclose the modulus of sigma at the chosen torsion point."""
    if hexagonal:
        # Duplication and quasi-periodicity at (2*omega + omega_2)/3.
        return (pi / (3 * F(3).sqrt())).exp()

    # At omega/2 the Jacobi product has positive factors. Bound the
    # logarithm of the omitted factors by a geometric series from n=17.
    x = (-2 * pi).exp()
    product = F(1)
    for n in range(1, 17):
        power = x**n
        product *= ((1 + power) / (1 - power))**2
    log_tail = 4 * x**17 / ((1 - x) * (1 - x**17))
    return omega / pi * (pi / 8).exp() * product * (F(0, 1) * log_tail).exp()


def verify_row(row, hexagonal, omega, area, counter):
    require(len(row)==12 and all(type(x) is int and x>0 for x in row[:-1])
            and type(row[-1]) is int and row[-1]>=0,"malformed disk cell")
    lo,d,M,W,b,r10,l10,tau,S,N,moment,first = row
    require(M%2==W%2==1 and 3<=M<=W<=200000000 and M<=b and
            lo<=d and r10>10 and l10>10,"invalid parameters")
    counter.stdin.write(f"{int(hexagonal)} {M} {W}\n")
    counter.stdin.flush()
    require(tuple(map(int,counter.stdout.readline().split()))==(N,moment,first),"disk count or moment")
    radius = omega*W/2
    inner = radius+omega
    outer = inner*l10/10
    require(omega>2 and inner>radius+1,"Cauchy circle")
    mean = omega*(F(moment)/(36*N)).sqrt()
    require(mean<=radius,"invalid mean square")
    center = omega*first*(F(3).sqrt() if hexagonal else F(1))/(6*N)
    require(center<=mean and N>1,"first moment")
    def squared_distance(r):
        return r**2+mean**2+2*r*center
    tail = (inner*mean/outer**2)**2/(2*(1-inner*radius/outer**2))
    gain = N*(outer.log()-squared_distance(inner).log()/2-inner*center/outer**2-tail)
    L,s1,s2 = sums(N-1,hexagonal,area)
    prefix = (N-1)*omega.log()+L
    def cardinal(r):
        # The omitted node has a further Taylor factor of degree < T0.
        return ((N-1)*(N*squared_distance(r)/(N-1)).log()/2
                +(r+radius).log()-prefix)
    X0,X1 = cardinal(inner),cardinal(outer)
    x = tau*H0
    hermite = X0.max(X1-gain)+s1/2+s2/4+log(2*N*x*x)/x
    q = F(10)/(r10-10)
    a = F(r10)*M/(10*(b+1))+F(1)/x
    v = (4*a*b+F(3*b)/x)/M+F(1)/x
    require((a*x+1)*(b+1)>8 and x>10,"height monotonicity")
    log_dim = ((a*x+1)*(b+1)).log()/x
    lx = F(0) if hexagonal else log(F(5)/4)
    K=M+4
    def height(order):
        return (order*(log(4)+F(103883)/100000*(1+log(b)))+a*lx
                +F(b)/tau+b*log(3*K)/x)
    local_initial = log(4)+a*lx+b*log(4*K)/x
    cost = (d*(height(v)+q*height(1))+q*local_initial+
            (1+q)*(d+1)*log_dim/2)
    def sigma(rad):
        return (2*a+F(b)/x)*(log(8)+pi*(rad+1)**2/(2*area*omega**2))
    growth = sigma(outer)+a*log(3)+b*(1+2*outer).log()/x
    require(gain>cost+growth+log(3)/x,"disk outer contraction")
    common = sigma(inner)+a*lx+(log(F(8)/7)+log(b)+b*log(4*K))/x
    err = (hermite+log(64)).max(v*log(64))+common
    require(F(S)/(tau+F(1)/H0)>cost+err+log(3)/x,"disk separation")
    return (S+lo-1)//lo


def conversion(data,K,c):
    D,m,J = (data[x] for x in ("D","m","mu"))
    require(data["H0"]==H0 and all(type(x) is int and x>=1 for x in (D,m,J)),
            "output header")
    t = m*H0
    beta = F(999)/1000
    require((1-beta)*t>log(2*F(D+1).sqrt())+log(D+1)/D,"Dirichlet")
    # Sum Diaz's s=3 contrapositive over all positive-weight powers.
    # The last term pays for 2^(delta*s) delta^(delta/2) at finite height.
    f = F(208)/625
    f_max = (beta-F(1)/3-(log(2)+log(D)/6)/t)/2
    require(f_max>f,"summed Diaz conversion")
    U = K+(10*K+20+H0-1)//H0
    require((U-K)*H0>10*K+log(100),"affine chart conversion")
    def ok(mult):
        return 208*D*mult>625*(U*D+c*K*mult+1)
    require(208*D>625*c*K and ok(m) and not ok(m-1),"least accepted multiplier")
    require(J==U*D+c*K*m+1,"claimed final exponent")
    return U


def run():
    start=monotonic()
    data=json.loads((HERE/"disk-certificate.json").read_text())
    require(set(data)=={"quarter","third"},"missing target")
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"columns"
        subprocess.run(["c++","-std=c++17","-O3",str(HERE/"verify_disk_counts.cpp"),
                        "-o",str(exe)],check=True)
        with subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as counter:
            for name in ("quarter","third"):
                hexagonal=name=="third"
                gamma=(F(1)/(3 if hexagonal else 4)).gamma()
                omega=gamma**3/(2*pi) if hexagonal else gamma**2/(8*pi).sqrt()
                area=F(3).sqrt()/2 if hexagonal else F(1)
                xi=F(3).sqrt()*pi/gamma**2 if hexagonal else (2*pi).sqrt()/gamma
                nome=(-pi*area).exp()
                require(base_sigma_abs(hexagonal, omega) > 1, "base sigma modulus")
                require(2<omega and omega<4 and pi/(area*omega**2)<2 and
                        2*(-pi*area/4).exp()*(1-3*nome**2/(1-nome**2))>F(1)/2 and
                        2/(1-nome)<3 and 6*omega/pi<8 and gamma<4 and 0<xi and xi<1
                        and F(1)/2 < pi/omega and pi/omega<2,"period constants")
                last,K=0,0
                for row in data[name]["cells"]:
                    require(row[0]==last+1,"coverage")
                    K=max(K,verify_row(row,hexagonal,omega,area,counter))
                    last=row[1]
                require(last==data[name]["D"] and last>0,"cutoff")
                U = conversion(data[name],K,3 if hexagonal else 4)
                print(name,"cells",len(data[name]["cells"]),"D",last,"K",K,"U",U,
                      "m",data[name]["m"],"J",data[name]["mu"],"H0",H0,flush=True)
            counter.stdin.close()
            require(counter.wait()==0,"column verifier")
    print(f"verification seconds: {monotonic()-start:.2f}")


if __name__=="__main__":
    run()
