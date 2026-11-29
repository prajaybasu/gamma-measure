module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.RingTheory.Localization.FractionRing

/-! Extending the coefficient derivation to fractions by base change of
Kähler differentials. -/
@[expose] public section
namespace GammaMeasure
open scoped Differential

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Differential R]

noncomputable abbrev fractionDifferential : Differential K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K
  let D := ((Algebra.linearMap R K).compDer Differential.deriv).liftKaehlerDifferential
  exact ⟨((D.liftBaseChange K).comp E.symm.toLinearMap).compDer (KaehlerDifferential.D ℤ K)⟩

theorem fractionDifferential_compatible :
    letI := fractionDifferential R K
    DifferentialAlgebra R K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let := fractionDifferential R K
  constructor
  intro r
  change LinearMap.liftBaseChange K _
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K).symm
      (KaehlerDifferential.D ℤ K (algebraMap R K r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end GammaMeasure
