module
public import GammaDiazRoots
public import GammaUniformDeduction
public import RS12.Proof

/-! Table-free effective and exponent bounds using the formal Rosser–Schoenfeld estimate. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real

theorem rosserSchoenfeldPrimeEstimate : PrimeEstimate :=
  chart_lcm_of_psi (fun _ hx ↦ RS_prime.theorem_12 hx)

theorem quarter_effective_table_free
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| :=
  quarter_effective rosserSchoenfeldPrimeEstimate (diazAt_all quarterXi)
    (uniform_budgets false)
    p q pos high

theorem third_effective_table_free
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| :=
  third_effective rosserSchoenfeldPrimeEstimate (diazAt_all thirdXi)
    (uniform_budgets true) p q pos high

theorem quarter_exponent_table_free (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent rosserSchoenfeldPrimeEstimate (diazAt_all quarterXi)
    (uniform_budgets false) ε he

theorem third_exponent_table_free (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent rosserSchoenfeldPrimeEstimate (diazAt_all thirdXi)
    (uniform_budgets true) ε he

end GammaMeasure.UniformLaw
