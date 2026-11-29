# Certified irrationality measures for two Gamma values

Prajay Basu

For reduced p/q with q > 0 and natural logarithmic height h = log max(|p|, q) ≥ H₀, the bound is |Γ − p/q| > exp(−Jh). In particular μ(Γ) ≤ J.

| Γ | J | H₀ | Degree cutoff | Cells |
|---|---:|---:|---:|---:|
| Γ(1/4) | 701934971139715373915 | 1000000 | 51798194527 | 454 |
| Γ(1/3) | 319102607999910413669 | 1000000 | 30285331547 | 443 |

Run from this directory with SageMath and a C++17 compiler supporting 128-bit integers on the path as `c++`. The verifier checks every degree cell with 224-bit MPFI intervals and exact integer lattice counts. The companion checks cover 62 disks, both interpolation product inequalities on sample circles, and six certificate mutations. Both programs compile the counters in temporary directories.

```sh
export PYTHONDONTWRITEBYTECODE=1
DOT_SAGE=$(mktemp -d) sage -python verify_disk.py
DOT_SAGE=$(mktemp -d) sage -python check_disk.py
```

To regenerate the certificate, run the generator and compare its SHA-256 digest. The generator enumerates horizontal rows. The verifier independently enumerates vertical columns.

```sh
DOT_SAGE=$(mktemp -d) sage -python gen_disk.py
shasum -a 256 disk-certificate.json
```

Expected SHA-256: `a09fdaa46d6d93ce300f96c44924af0608b8646babc694c52c9810ac490dbde8`.

On arm64 macOS with SageMath 10.9 and Apple Clang 21, generation took 7.43 s and verification took 8.67–12.74 s (program timers, excluding Sage startup). In `disk-certificate.json`, the key `"mu"` stores the certified integer exponent `J`. The finite certificate assumes the analytic identities, rank and interpolation estimates, determinant argument, and Diaz inequality proved or cited in the accompanying paper. Code is released under the MIT License (`LICENSE`).
