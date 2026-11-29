module
public import GammaLatticePacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Areas and polar second moments of a disk cut by two horizontal lines. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Set
open scoped Interval

def chord (R y : ℝ) := sqrt (R^2 - y^2)
def chordEnergy (R y : ℝ) := 2 * (chord R y)^3/3 + 2 * y^2 * chord R y

private theorem trig_subst (g : ℝ → ℝ) (hg : Continuous g) (R u : ℝ) :
    (∫ y in -(R * sin u)..(R * sin u), g y) =
    ∫ a in -u..u, g (R * sin a) * (R * cos a) := by
  have changeVar := intervalIntegral.integral_comp_mul_deriv (a := -u) (b := u)
    (fun a _ => (Real.hasDerivAt_sin a).const_mul R) (by fun_prop) hg
  simpa [Function.comp_def] using changeVar.symm

private theorem chord_at {R u a : ℝ} (r : 0 ≤ R) (u0 : 0 ≤ u) (u1 : u ≤ π / 2)
    (ha : a ∈ uIcc (-u) u) : chord R (R*sin a) = R*cos a := by
  rw [uIcc_of_le (by linarith)] at ha
  have ca := Real.cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  have ident : R^2 - (R*sin a)^2 = (R*cos a)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).le (sq_nonneg R),
      mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).ge (sq_nonneg R)]
  rw [chord, ident, sqrt_sq (mul_nonneg r ca)]

private theorem cos4 (u : ℝ) : cos (4*u) = 2*(2*(cos u)^2-1)^2-1 := by
  rw [show 4*u = 2*(2*u) by ring, cos_two_mul, cos_two_mul]

theorem chord_integrals {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    let u := arcsin (h/R)
    (∫ y in -h..h, 2 * chord R y) = R^2*(2*u + sin (2*u)) ∧
    (∫ y in -h..h, chordEnergy R y) = R^4*(u + sin (2*u)/3 - sin (4*u)/12) := by
  intro u
  have ratio := div_nonneg hp rp.le
  have endpt : R*sin u = h := by
    dsimp [u]
    rw [sin_arcsin (by linarith) ((div_le_one rp).2 cap)]
    field_simp
  have u0 := Real.arcsin_nonneg.mpr ratio
  have u1 := Real.arcsin_le_pi_div_two (h/R)
  have two (z : ℝ) := (Real.hasDerivAt_sin (2*z)).comp z ((hasDerivAt_id z).const_mul 2)
  have four (z : ℝ) := (Real.hasDerivAt_sin (4*z)).comp z ((hasDerivAt_id z).const_mul 4)
  constructor
  · rw [← endpt, trig_subst (fun y => 2*chord R y) (by unfold chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^2*(z + sin (2*z)/2)) (2*chord R (R*sin a)*(R*cos a)) a := by
      rw [chord_at rp.le u0 u1 ha]
      convert (((hasDerivAt_id a).add ((two a).div_const 2)).const_mul (R^2)) using 1
      · rfl
      rw [cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring
  · rw [← endpt, trig_subst (chordEnergy R) (by unfold chordEnergy chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^4*(z/2 + sin (2*z)/6 - sin (4*z)/24))
        (chordEnergy R (R*sin a)*(R*cos a)) a := by
      rw [chordEnergy, chord_at rp.le u0 u1 ha]
      convert (((((hasDerivAt_id a).div_const 2).add ((two a).div_const 6)).sub
        ((four a).div_const 24)).const_mul (R^4)) using 1
      · rfl
      rw [cos4, cos_two_mul]
      have eqn : sin a^2 = 1-cos a^2 := by linarith [Real.sin_sq_add_cos_sq a]
      ring_nf
      rw [eqn]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chordEnergy chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring

end GammaMeasure.UniformLaw
