# A degree law for the clipped interpolation disk

For degree $d\ge1$, put $t=\max(48,1+\lfloor\sqrt{d-1}\rfloor)$. Both period lattices use $M=36t+1$ rows, diameter $W=40t+1$, vertical degree $54M$, jet scale $8t$, rank ratio $9/5$, and outer radius four times the inner radius. The slope is $L t^3$.

| Argument | Degree cap | L | Irrationality exponent bound |
| --- | ---: | ---: | ---: |
| 1/4 | 70,000,000,000 | 15,200 | 909,688,988,913,294,915,201 |
| 1/3 | 45,000,000,000 | 16,100 | 486,668,488,680,482,058,001 |

Both exponents hold from logarithmic height $10^6$. The theorem `UniformLaw.uniform_budgets` proves the two inequalities for the actual nodes at every degree up to the indicated cap. The proof bounds the canonical sigma product on the two period lattices and derives Diaz's three-root estimate for every real argument. [Sigma bound](../lean/GammaSigmaOrbit.lean) · [Root inequality](../lean/GammaDiazRoots.lean) Lean supplies the Rosser–Schoenfeld estimate from its ported proof and checks all numerical comparisons in the uniform law. The [exponent theorems](../lean/GammaIrrationalityExponent.lean) also express the bounds using Mathlib's `LiouvilleWith` predicate.

## Which disk is counted?

In units of the real period, nodes have horizontal spacing one and vertical spacing $v=1$ or $\sqrt3/2$. The row ordinates are $vn+o$, where $o=0$ or $v/3$, respectively. Only rows $|n|\le18t$ and nodes of radius at most $W/2$ are retained. A full-disk area estimate can overcount by order $W^2$ when the aspect ratio stays fixed. The Lean example `full_disk_deficit` makes this explicit in the square case at $W=2M+1$.

Tile the plane with rectangles of width one and height $v$ centred at the nodes of the infinite translated lattice. The horizontal shift may vary by row. Boundaries have zero area. In units of $t$, write $U$ for the union of rectangles corresponding to the retained nodes, and let $B(R,h)$ be the disk of radius $R$ clipped by $|y|\le h$. With $e=1/48$ and $b=\sqrt{1+v^2}/2$,
$$
 B(20+(1/2-b)e,18v)\subseteq U\subseteq
 B(20+(51/100+b)e,18v+(v/2+o)e).
$$
For the left inclusion the containing rectangle has its centre within $b/t$, and the retained strip extends at least $18v$ on either side since $o\le v/2$. For the right inclusion enlarge the disk by one half diagonal and the strip by one half row. The outer radius has an extra $1/(100\cdot48)$ in scaled units to make the disk inequality strict. These bounds use $b\ge1/2$ and $1/t\le e$.

For $u=\arcsin(h/R)$, integration over the horizontal chords, with $y=R\sin\theta$, gives the area and polar second moment
$$
 A=R^2(2u+\sin 2u),\qquad I=R^4(u+\sin(2u)/3-\sin(4u)/12).
$$
Write $A_0,A_1$ for the inner and outer areas, $I_1$ for the outer polar moment, and $R_+$ for the outer radius. The node count satisfies $A_0/v\le N/t^2\le A_1/v$. In units of the real period times $t$, the centroid norm is at most $(A_1-A_0)R_+/A_0$ and the mean squared radius is at most $I_1/A_0$. Indeed the integral of position over the symmetric inner region vanishes and each rectangle has its node as centroid. The polar moment of a rectangle about the origin includes its nonnegative internal moment as well as the squared norm of its centre times its area.

There is a stronger first-moment estimate that requires no integration. The square disk is invariant under reflection in the real axis. On the hexagonal disk, send a positive row index $n$ to $-n$, with the horizontal coordinate fixed. The image is inside the disk, since its ordinate is closer to zero. Pairing in this direction proves that the mean index is at most zero. Sending $n<-1$ to $-2-n$ preserves horizontal parity and moves the ordinate toward zero. Pairing about $-1$ gives a mean index of at least $-1$. Thus the centroid norm in period units is at most $2v/3$ for every radius. The checker uses this sharper bound.

The Lean proof in `GammaUniformArea` sums the area of closed rectangles for the lower count, and uses pairwise disjoint open rectangles for the upper count and polar moment. A rectangle centred at $(x,y)$ contributes exactly $v[x^2+y^2+(1+v^2)/12]$ to the polar moment. Fubini's theorem and the two chord antiderivatives evaluate the integral over the larger clipped disk. The theorem `UniformLaw.physical_moments` restores the real period and applies at every integer $t\ge48$.

## Neighbour sums and normalized margins

Put $n=N-1$ and $c=\pi/v$. In period units the bounds on the logarithmic, reciprocal and reciprocal-square sums in `certificateNeighborSum` are
$$
 L(n)\ge(n/2)\log(n/c)+n(\log(0.9)-1/2)-900,\quad
 S_1(n)\le n/8+400,\quad S_2(n)\le n/64+400.
$$
For the prefix, the zero-indexed ordered radius at $j$ is at least one and at least $\sqrt{(j+2)/c}-0.9$. Thus throughout the unit interval $[j,j+1]$ it dominates $\max(1,\sqrt{x/c}-0.9)$. The tail integral uses a radius at least eight and at least $\sqrt{(x+1)/c}-0.9$. For $x\ge81c$ both lower envelopes dominate $0.9\sqrt{x/c}$. Dropping the positive part of its logarithm below $81c$ costs at most $400\log(8.1)<900$. Integrating the logarithm gives the displayed lower bound. For either reciprocal moment, the part before $c(8+0.9)^2<400$ costs at most 400. The remaining integrand is bounded by $1/8$ or $1/64$.

In the code all radii in `V`, `X` and `sigma` are measured in units of the period times $t$. The inner radius is between 20 and $20+3e/2$. The scaled support radius is at most $20+e/2$. Substitution of the count and moment bounds into `DiskCell.gain` gives `gain` as a lower bound on gain divided by $t^2$. To see the cancellation in `X`, set $n_0=A_0/v-e^2$. Then $n\ge n_0t^2$, $N/n\le 1+e^2/n_0$, and the term $(n/2)\log(n/c)$ in the lower bound for $L(n)$ cancels the growing log-radius term in `diskCardX`. The single logarithm left outside this product is bounded using the real period $\omega<6$, which follows from $6\omega/\pi<8$. Clamp the remaining per-node upper bound to zero before multiplying by the *upper* node count. These steps yield the expression in `X`.

For the determinant terms take $x=8tH_0$, $H_0=10^6$. Bound the positive logarithms at the largest $t$ and their reciprocal denominators at the smallest. The variable `a` bounds the horizontal degree rate, `z` bounds the differentiated degree rate, and `q` is the exact rank loss. The cost bound uses $d/t^2\le1$ and includes the reserve $\log(3)/(xt^2)$. The growth and common-error bounds use the enlarged sigma radius $r+e/2$ since $\omega\ge2$. The two printed slacks compare normalized gain against cost plus growth, and slope against cost plus interpolation error. These sign computations use 224-bit outward-rounded intervals. They do not read any degree rows.

## Kernel verification

Lean proves the following strict lower bounds for the two fixed envelopes. The sine estimates use a Taylor remainder on a small interval and the triple-angle identity. Rational sine comparisons enclose the four inverse sines on their monotonicity interval. For each logarithm the proof removes a power of two and bounds the remaining odd power series and its tail. All final interval comparisons reduce in the kernel. [Rational enclosures](../lean/GammaScalarArithmetic.lean) · [Fixed margins](../lean/GammaUniformSlacks.lean)

| Lattice | Contraction margin | Separation margin |
| --- | ---: | ---: |
| Square | $>15.87$ | $>78.64$ |
| Hexagonal | $>5.51$ | $>99.99$ |

For the all-degree deduction, lengths are divided by the period times the scale and counts by the scale squared. The clipped-integral proof bounds the scaled count, centroid and second moment for the actual nodes. These bounds give a single interval for each input on each lattice. The identity in `cardinal_scale` cancels the scale-dependent logarithm against the neighbour sum. Evaluating the two normalized inequalities on the full intervals gives strict positivity throughout. The theorem `uniform_budgets` transfers these signs back to the determinant and separation inequalities used for the Gamma bounds. [Normalized parameter ranges](../lean/GammaUniformBudget.lean) · [Change of scale](../lean/GammaUniformTransport.lean) · [Deduction](../lean/GammaUniformDeduction.lean)

From the repository root, build the two effective and two asymptotic endpoints with

```sh
(cd lean && lake build GammaIrrationalityExponent)
```

This target imports no degree table and requires no external numerical replay. The full `lake build` also checks the sharper tabulated branch and runs the project axiom audit. The original independent 224-bit comparison of the fixed envelopes is available with `DOT_SAGE=$(mktemp -d) sage -python uniform-disk/verify_constants.py`.
