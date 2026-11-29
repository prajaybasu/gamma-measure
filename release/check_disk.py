"""Independent small-disk enumeration, product inequalities and rejection tests."""
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from sage.all import ComplexIntervalField
from verify_disk import F, conversion, pi, verify_row

HERE = Path(__file__).resolve().parent
C = ComplexIntervalField(F.precision())


def points(hexagonal, rows, diameter):
    out = []
    for n in range(-(rows//2), rows//2+1):
        for j in range(-diameter-rows, diameter+rows+1):
            x = 6*j+3-(3*n if hexagonal else 0)
            y = 3*n+1 if hexagonal else 6*n
            r2 = x*x+(3 if hexagonal else 1)*y*y
            if r2 <= 9*diameter**2:
                out.append((x, y, r2))
    return out


def test_products(hexagonal):
    pts = points(hexagonal, 3, 5)
    scale = F(3).sqrt() if hexagonal else F(1)
    nodes = [C(x,y*scale)/6 for x,y,_ in pts]
    mean = abs(sum(nodes)/len(nodes))
    second = F(sum(r2 for _,_,r2 in pts))/(36*len(pts))
    n = len(nodes)
    rho, inner, outer = F(5)/2,F(7)/2,F(9)
    v = inner/outer**2
    def moment_bound(r):
        return r*r+second+2*r*mean
    gain = n*((outer/moment_bound(inner).sqrt()).log()-v*mean
              -v*v*second/(2*(1-v*rho)))
    for angle in range(12):
        direction = (C(0,2*pi*angle/12)).exp()
        for r in (inner,outer):
            z = r*direction
            dist = [abs(z-y) for y in nodes]
            product = F(1)
            for length in dist:
                product *= length
            bound = ((n*moment_bound(r)/(n-1)).log()*(n-1)/2).exp()
            assert all(product/item < bound for item in dist)
            if r == inner:
                schwarz = product*outer**n
                for y in nodes:
                    schwarz /= abs(outer**2-y.conjugate()*z)
                assert schwarz < (-gain).exp()


def rejected(call, label):
    try:
        call()
    except ValueError as error:
        if label in str(error):
            return
        raise
    raise AssertionError(f"accepted mutation: {label}")


def points_fast(hexagonal, rows, diameter):
    from math import isqrt
    cnt, energy, vsum = 0, 0, 0
    lim = 9*diameter*diameter
    for n in range(-(rows//2), rows//2+1):
        y = 3*n+1 if hexagonal else 6*n
        rem = lim - (3 if hexagonal else 1)*y*y
        if rem < 0:
            continue
        xmax = isqrt(rem)
        shift = 3 - (3*n if hexagonal else 0)
        jlo = (-xmax - shift + 5)//6
        jhi = (xmax - shift)//6
        for j in range(jlo, jhi+1):
            x = 6*j + shift
            r2 = x*x + (3 if hexagonal else 1)*y*y
            if r2 <= lim:
                cnt += 1
                energy += r2
                vsum += y
    return (cnt, energy, abs(vsum))


def main():
    with TemporaryDirectory() as tmp:
        cases = [(g,m,w) for g in (0,1) for m in range(3,22,2)
                 for w in (m,m+2,m+8)] + [(0,1341,1877),(1,1341,1877)]
        inputs = "".join(f"{g} {m} {w}\n" for g,m,w in cases)
        expected = []
        for g,m,w in cases:
            if w <= 29:
                pts = points(g,m,w)
                expected.append((len(pts), sum(row[2] for row in pts),
                                 abs(sum(row[1] for row in pts))))
            else:
                expected.append(points_fast(g,m,w))
        for file in ("disk_rows","verify_disk_counts"):
            exe = Path(tmp)/file
            subprocess.run(["c++","-std=c++17","-O2",str(HERE/(file+".cpp")),
                            "-o",str(exe)],check=True)
            out = subprocess.check_output([exe],input=inputs,text=True)
            assert [tuple(map(int,line.split())) for line in out.splitlines()] == expected
        data = json.loads((HERE/"disk-certificate.json").read_text())["quarter"]
        first_row = data["cells"][0]
        omega = (F(1)/4).gamma()**2/(8*pi).sqrt()
        with subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as count:
            for index in (9,10,11,8):
                row = first_row.copy()
                row[index] = 1 if index==8 else row[index]+1
                label = "disk separation" if index==8 else "disk count or moment"
                rejected(lambda: verify_row(row,False,omega,F(1),count),label)
            count.stdin.close()
            assert count.wait()==0
        K = max((r[8]+r[0]-1)//r[0] for r in data["cells"])
        for field,reason in (("m","least accepted"),("mu","claimed final")):
            mutated = dict(data)
            mutated[field] -= 1
            rejected(lambda: conversion(mutated,K,4),reason)
    for g in (0,1):
        test_products(g)
    print("62 exact disks (including M=1341, W=1877), both product bounds on two lattices, 6 rejected mutations")


if __name__ == "__main__":
    main()
