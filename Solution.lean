module

public import GammaExponent

public section

/-!
# Proved solution: table-free effective irrationality measures for `Γ(1/4)` and `Γ(1/3)`

Comparator checks that `GammaMeasure.main` matches `Challenge.lean` identically
and depends only on `propext`, `Quot.sound`, and `Classical.choice`.
-/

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
          Real.exp (-486668488680482058001 * h) < |Real.Gamma (1 / 3) - (p : ℝ) / q|)) :=
  GammaExponent.main
