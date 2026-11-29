"""Check the two scalar envelopes in README.md. No degree rows are read or generated."""
from math import isqrt

from sage.all import RealIntervalField

I = RealIntervalField(224)
PI = I.pi()
H = 10**6
T_MIN = 48


def log(x):
    return I(x).log()


def area_energy(radius, half_height):
    # Both boxes in this calculation lie strictly inside the vertical radius.
    ratio = half_height / radius
    assert 0 < ratio and ratio < 1
    angle = ratio.arcsin()
    return (radius**2 * (2*angle + (2*angle).sin()),
            radius**4 * (angle + (2*angle).sin()/3 - (4*angle).sin()/12))


def verify(hexagonal, D, slope):
    spacing = I(3).sqrt()/2 if hexagonal else I(1)
    offset = spacing/3 if hexagonal else I(0)
    t_max = isqrt(D-1)+1
    e = 1/I(T_MIN)
    padding = (1+spacing**2).sqrt()/2
    # M=36t+1 and W=40t+1. Coordinates use units of omega*t here.
    small_radius = 20+(I(1)/2-padding)*e
    large_radius = 20+(I(51)/100+padding)*e
    a0, _ = area_energy(small_radius, 18*spacing)
    a1, energy = area_energy(large_radius, 18*spacing+(spacing/2+offset)*e)
    N0, N1 = a0/spacing, a1/spacing
    n0 = N0-e**2
    assert 0 < n0 and 0 < e and spacing/2 >= offset and padding >= I(1)/2
    rms = (energy/a0).sqrt()
    centroid = I(3).sqrt()*e/3 if hexagonal else I(0)
    assert 0 <= centroid and centroid < rms
    i0, i1 = I(20), 20+3*e/2
    radius = 20+e/2

    def V(r):
        return r**2 + 2*r*centroid + rms**2

    lam = 4
    vstar = 1/(lam**2*i0)
    assert vstar*radius < 1
    gain_per_node = log(lam*i0/V(i1).sqrt()) - vstar*centroid - vstar**2*rms**2/(2*(1-vstar*radius))
    assert 0 < gain_per_node
    gain = N0*gain_per_node

    c = PI/spacing
    assert 81*c < 400 and 400*log(I(81)/10) < 900 and c*(8+I(9)/10)**2 < 400

    def X(r):
        per_node = log((1+e**2/n0)*c*V(r)/n0)/2 + I(1)/2 - log(I(9)/10)
        return N1*per_node.max(0) + e**2*(900+log(6*(r+radius)*t_max))

    inverses = (N1/8 + 400*e**2)/2 + (N1/64 + 400*e**2)/4
    grav = X(i1).max(X(lam*i1)-gain) + inverses
    rank, beta, T = I(18)/10, 54, 8
    q = 1/(rank-1)
    x0, x1 = I(H*T*T_MIN), I(H*T*t_max)
    a = rank/beta+1/x0
    z = 4*a*beta+3*beta/x0+1/x0
    b_scaled = beta*(36+e)
    b_max = b_scaled*t_max
    K_max = (36+e)*t_max+4
    lx = I(0) if hexagonal else log(I(5)/4)
    rho = log(4)+a*lx+b_scaled*log(4*K_max)/(T*H)
    col = a*lx+b_scaled/T+b_scaled*log(3*K_max)/(T*H)
    ell = log(4)+I(103883)/100000*(1+log(b_max))
    cost = ((1+q)*col+(z+q)*ell+q*rho*e**2
            +(1+q)*(1+e**2)*log((a*x1+1)*(b_max+1))/(2*x0))
    cost += log(3)*e**2/x0

    def sigma(r):
        return log(8)*e**2+PI*(r+e/2)**2/(2*spacing)

    coeff = 2*a+b_scaled/(T*H)
    growth = (coeff*sigma(lam*i1)+a*log(3)*e**2
              +b_scaled/(T*H)*log(1+12*lam*i1*t_max)*e**2)
    common = (coeff*sigma(i1)+a*lx*e**2+(log(I(8)/7)+log(b_max))*e**2/x0
              +b_scaled*log(4*K_max)/(T*H)*e**2)
    err = (grav+(log(2*N1*t_max**2*x1*x1)/x0+log(64))*e**2).max(z*log(64)*e**2)+common
    contraction = gain-cost-growth
    slope_slack = slope-(T+e/H)*(cost+err)
    assert 0 < contraction and 0 < slope_slack
    K = slope*max(T_MIN**3,t_max+7)
    U = K+(10*K+100+H-1)//H
    c_chart = 3 if hexagonal else 4
    denominator = 208*D-625*c_chart*K
    assert denominator > 0
    m = 625*(U*D+1)//denominator+1
    J = U*D+c_chart*K*m+1
    assert 208*D*m > 625*J and (U-K)*H >= 10*K+100
    print('hexagonal' if hexagonal else 'square', 'normalized contraction slack',contraction,
          'normalized slope slack',slope_slack,'conditional J',J)


if __name__ == '__main__':
    verify(False, 70_000_000_000, 15200)
    verify(True, 45_000_000_000, 16100)
