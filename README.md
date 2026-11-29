# Irrationality measures for two Gamma values

The paper proves effective bounds for approximating Γ(1/4) and Γ(1/3) by reduced fractions of logarithmic height at least 1,000,000. The corresponding irrationality exponents are at most 701934971139715373915 and 319102607999910413669.

Read the [paper](paper/main.pdf), the [Lean proof and its assumptions](lean/README.md), and the [numerical certificate](release/README.md).

```sh
lake exe cache get && lake build
./scripts/verify-comparator.sh
cmp lean/disk-certificate.json release/disk-certificate.json
(cd release && PYTHONDONTWRITEBYTECODE=1 DOT_SAGE=$(mktemp -d) sage -python verify_disk.py)
(cd release && PYTHONDONTWRITEBYTECODE=1 DOT_SAGE=$(mktemp -d) sage -python check_disk.py)
```

A second proof uses one disk law for every degree up to the caps 7×10¹⁰ and 4.5×10¹⁰ (described in [uniform-disk/README.md](uniform-disk/README.md)). It gives irrationality exponents at most 909688988913294915201 and 486668488680482058001 at the same height threshold. Lean checks all numerical inequalities for these bounds and proves the Rosser–Schoenfeld estimate, the sigma growth bound from the canonical product, and Diaz's three-root inequality from the integer resultant. The [statement](Challenge.lean) (also in [lean/GammaExponentStatement.lean](lean/GammaExponentStatement.lean)) gives the eventual denominator estimate, the supremum bound and the effective height estimate using only Mathlib vocabulary, with zero mathematical hypotheses. Run `lake build GammaExponent Solution AuditAxioms` or `./scripts/verify-comparator.sh` to check the proof.

Original code is distributed under the [MIT License](LICENSE). See [NOTICE](NOTICE) for the upstream Apache-licensed Lean adaptations.
