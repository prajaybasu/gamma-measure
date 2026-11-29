module
public import Mathlib

/-! The three assertions for each Gamma value, stated entirely in Mathlib vocabulary. -/
@[expose] public section
namespace GammaExponent

def Bounds (x J : ℝ) : Prop :=
  (∀ ν : ℝ, J < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
    (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / q|) ∧
  sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
    0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ J ∧
  (∀ p q : ℤ, 0 < q →
    let h := Real.log (max |(p : ℝ)| (q : ℝ))
    10 ^ 6 ≤ h → Real.exp (-J * h) < |x - (p : ℝ) / q|)

def Statement : Prop :=
  Bounds (Real.Gamma (1 / 4)) 909688988913294915201 ∧
  Bounds (Real.Gamma (1 / 3)) 486668488680482058001

end GammaExponent
