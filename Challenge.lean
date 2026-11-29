module

public import Mathlib

public section

/-!
# Advertised statement: table-free effective irrationality measures for `Γ(1/4)` and `Γ(1/3)`

For `Γ(1/4)` with `J = 909688988913294915201` and `Γ(1/3)` with `J = 486668488680482058001`,
each value satisfies:
1. Every exponent `ν > J` yields an eventual `q ^ (-ν)` lower bound for all integer
   fractions `p / q`.
2. The supremum of exponents attained by infinitely many rational approximations is at most `J`.
3. Every fraction `p / q` (`q > 0`) of logarithmic height `h = log(max(|p|, q)) ≥ 10^6` satisfies
   `|Γ - p / q| > exp(-J * h)`.
-/

/-- Table-free, zero-hypothesis effective irrationality bounds for `Real.Gamma (1 / 4)`
and `Real.Gamma (1 / 3)`. -/
theorem GammaMeasure.main :
    ((∀ ν : ℝ, 909688988913294915201 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
        (q : ℝ) ^ (-ν) ≤ |Real.Gamma (1 / 4) - (p : ℝ) / q|) ∧
      sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |Real.Gamma (1 / 4) - (r : ℝ)| ∧
        |Real.Gamma (1 / 4) - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ 909688988913294915201 ∧
      (∀ p q : ℤ, 0 < q →
        let h := Real.log (max |(p : ℝ)| (q : ℝ))
        10 ^ 6 ≤ h →
          Real.exp (-909688988913294915201 * h) < |Real.Gamma (1 / 4) - (p : ℝ) / q|)) ∧
    ((∀ ν : ℝ, 486668488680482058001 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
        (q : ℝ) ^ (-ν) ≤ |Real.Gamma (1 / 3) - (p : ℝ) / q|) ∧
      sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |Real.Gamma (1 / 3) - (r : ℝ)| ∧
        |Real.Gamma (1 / 3) - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ 486668488680482058001 ∧
      (∀ p q : ℤ, 0 < q →
        let h := Real.log (max |(p : ℝ)| (q : ℝ))
        10 ^ 6 ≤ h →
          Real.exp (-486668488680482058001 * h) < |Real.Gamma (1 / 3) - (p : ℝ) / q|)) := by
  sorry
