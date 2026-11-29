/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under the Apache 2.0 license. Adapted from lean-DLMF at
1585f72ef686b908561923261945614cd174d852 to the full-period Weierstrass API.
-/
module
public import Mathlib

/-! The real cubic period integral, from DLMF 23.5.7. -/
@[expose] public noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Real
namespace GammaMeasure.HexPeriod
open intervalIntegral in
private theorem integral_cpow_div_one_add_cpow (a b : ℂ) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (a - 1) / (1 + (t : ℂ)) ^ (a + b) =
      betaIntegral a b := by
  -- The substitution `u = t / (1 + t)` maps `(0, ∞)` onto `(0, 1)`.
  set f : ℝ → ℝ := fun t => t / (1 + t) with hf
  set f' : ℝ → ℝ := fun t => 1 / (1 + t) ^ 2 with hf'
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hd : HasDerivAt f (f' t) t := by
      convert (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1 using 1
      · rfl
      · simp only [hf', id]
        ring
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 1 + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
    have hy' : 1 + y ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hy])
    simp only [hf] at hxy
    field_simp at hxy
    linarith
  have himage : f '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : 0 < t := ht
      refine ⟨by positivity, ?_⟩
      rw [hf, div_lt_one (by linarith)]
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨u / (1 - u), div_pos h0 (by linarith), ?_⟩
      have : 1 - u ≠ 0 := ne_of_gt (by linarith)
      simp only [hf]
      field_simp
      ring
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - 1))
  rw [himage] at key
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    key]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have ht1 : 0 < 1 + t := by linarith
  have hft : 0 < f t := by simp only [hf]; positivity
  have hcpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
      (x : ℂ) ^ s = Complex.exp (Real.log x * s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have hlogf : Real.log (f t) = Real.log t - Real.log (1 + t) := by
    simp only [hf]
    exact Real.log_div ht0.ne' ht1.ne'
  have h1f : 1 - f t = (1 + t)⁻¹ := by
    simp only [hf]
    field_simp
    ring
  have habs : |f' t| = Real.exp (-2 * Real.log (1 + t)) := by
    rw [abs_of_pos (by simp only [hf']; positivity),
      show -2 * Real.log (1 + t) = -(Real.log (1 + t) + Real.log (1 + t)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log ht1]
    simp only [hf']
    ring
  have e2 : (1 + (t : ℂ)) ^ (a + b) = Complex.exp (Real.log (1 + t) * (a + b)) := by
    rw [← hcpow _ ht1]
    push_cast
    rfl
  have e4 : (1 - ((f t : ℝ) : ℂ)) ^ (b - 1) = Complex.exp (-Real.log (1 + t) * (b - 1)) := by
    rw [show (1 - ((f t : ℝ) : ℂ)) = ((1 - f t : ℝ) : ℂ) by push_cast; rfl,
      hcpow _ (by rw [h1f]; positivity), h1f, Real.log_inv]
    push_cast
    rfl
  rw [hcpow _ ht0, e2, hcpow _ hft, e4, habs, Complex.real_smul, Complex.ofReal_exp, hlogf,
    ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- `Γ(1/2)Γ(1/6)/Γ(2/3) = 3·2^{2/3}Γ(1/3)³/(4π)`. -/
private lemma gamma_half_sixth_div :
    Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) =
      3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hdup
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hrefl
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqπ : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hg23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Real.Gamma_one_half_eq, div_eq_div_iff hg23.ne' (by positivity)]
  have hπ := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  -- Γ(2/3) = 2π/(√3 Γ(1/3))
  have hG : Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) = 2 * π := by
    field_simp at hrefl
    linear_combination hrefl
  -- Γ(1/6) = Γ(1/3) 2^{2/3} √π / Γ(2/3)
  have h6 : Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * 2 ^ (2 / 3 : ℝ) * Real.sqrt π := hdup
  apply mul_right_cancel₀ hg23.ne'
  linear_combination 4 * π * Real.sqrt π * h6 +
    4 * π * Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * hsqπ -
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) *
      (Real.Gamma (2 / 3) * (Real.sqrt 3 * Real.Gamma (1 / 3)) + 2 * π) * hG +
    (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 * Real.Gamma (2 / 3) ^ 2 * hsq3


/-- `∫₀^∞ y^{-1/2}(1+y)^{-2/3} dy = B(1/2, 1/6)`. -/
private lemma integral_Ioi_rpow_mul_one_add_rpow :
    ∫ y in Ioi (0 : ℝ), y ^ (-(1 / 2) : ℝ) * (1 + y) ^ (-(2 / 3) : ℝ) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) := by
  have h := integral_cpow_div_one_add_cpow (1 / 2) (1 / 6)
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 2) (t := 1 / 6) (by norm_num)
    (by norm_num)
  have hcongr :
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - 1) / (1 + (t : ℂ)) ^ ((1 / 2 : ℂ) + 1 / 6)
      = ∫ t : ℝ in Ioi 0, ((t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) ≤ t := le_of_lt ht
    have h1 : (0 : ℝ) ≤ 1 + t := by linarith
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) + 1 / 6 = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow ht', show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow h1, Real.rpow_neg h1, ← div_eq_mul_inv]
    push_cast; ring
  rw [hcongr, integral_complex_ofReal] at h
  have hG : betaIntegral (1 / 2) (1 / 6) =
      ((Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    have hg : Complex.Gamma (1 / 2 + 1 / 6) ≠ 0 := by
      rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
      exact_mod_cast (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    have hB' : betaIntegral (1 / 2) (1 / 6) =
        Complex.Gamma (1 / 2) * Complex.Gamma (1 / 6) / Complex.Gamma (1 / 2 + 1 / 6) := by
      rw [eq_div_iff hg, mul_comm]; exact hB.symm
    rw [hB']
    rw [show (1 / 2 + 1 / 6 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.Gamma_ofReal]
    push_cast; ring
  rw [hG] at h
  exact_mod_cast h

/-- `∫_c^∞ du/√(u³ - c³) = B(1/2, 1/6)/(3√c)` for `c > 0`. -/
private lemma integral_Ioi_one_div_sqrt_cube_sub {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      1 / (3 * Real.sqrt c) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 6) / Real.Gamma (2 / 3)) := by
  set φ : ℝ → ℝ := fun y => c * (1 + y) ^ ((3 : ℝ)⁻¹) with hφ
  set φ' : ℝ → ℝ := fun y => c * (1 * (3 : ℝ)⁻¹ * (1 + y) ^ ((3 : ℝ)⁻¹ - 1)) with hφ'
  have hcube : ∀ y : ℝ, 0 ≤ 1 + y → ((1 + y) ^ ((3 : ℝ)⁻¹)) ^ 3 = 1 + y := fun y hy => by
    simpa using Real.rpow_inv_natCast_pow hy (n := 3) (by norm_num)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' y) (Ioi 0) y := by
    intro y hy
    have hy' : (0 : ℝ) < 1 + y := by have := mem_Ioi.mp hy; linarith
    exact ((((hasDerivAt_id y).const_add 1).rpow_const (Or.inl hy'.ne')).const_mul c)
      |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have h1 := congrArg (fun w => (w / c) ^ 3) hxy
    simp only [hφ, mul_div_cancel_left₀ _ hc.ne'] at h1
    rw [hcube x (by have := mem_Ioi.mp hx; linarith),
      hcube y (by have := mem_Ioi.mp hy; linarith)] at h1
    linarith
  have himg : φ '' Ioi 0 = Ioi c := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : 1 < (1 + y) ^ ((3 : ℝ)⁻¹) :=
        Real.one_lt_rpow (by have := mem_Ioi.mp hy; linarith) (by norm_num)
      change c < c * (1 + y) ^ ((3 : ℝ)⁻¹)
      nlinarith
    · intro hu
      have hu' : c < u := hu
      refine ⟨(u / c) ^ 3 - 1, ?_, ?_⟩
      · have : 1 < u / c := (one_lt_div hc).mpr hu'
        change 0 < (u / c) ^ 3 - 1
        nlinarith [one_lt_pow₀ this (by norm_num : (3 : ℕ) ≠ 0)]
      · change c * (1 + ((u / c) ^ 3 - 1)) ^ ((3 : ℝ)⁻¹) = u
        rw [show 1 + ((u / c) ^ 3 - 1) = (u / c) ^ 3 by ring]
        have := Real.pow_rpow_inv_natCast (x := u / c) (n := 3) (div_pos (hc.trans hu') hc).le
          (by norm_num)
        simp only [Nat.cast_ofNat] at this
        rw [this]; field_simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← integral_Ioi_rpow_mul_one_add_rpow, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  have h3 : φ y ^ 3 - c ^ 3 = c ^ 3 * y := by
    simp only [hφ]; rw [mul_pow, hcube y hy1.le]; ring
  simp only [smul_eq_mul]
  rw [h3, Real.sqrt_mul (by positivity), show c ^ 3 = c ^ 2 * c by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  simp only [hφ']
  rw [show (3 : ℝ)⁻¹ - 1 = -(2 / 3) by norm_num, Real.rpow_neg hy1.le,
    abs_of_pos (by positivity), Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.mpr hc
  have := Real.sqrt_pos.mpr hy0
  field_simp


/-- `∫_c^∞ du/√(u³ - c³) = 2^{2/3}Γ(1/3)³/(4π√c)` for `c > 0`. -/
theorem integral_Ioi_one_div_sqrt_cube_sub_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi c, 1 / Real.sqrt (u ^ 3 - c ^ 3) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * π * Real.sqrt c) := by
  rw [integral_Ioi_one_div_sqrt_cube_sub hc, gamma_half_sixth_div]
  have := Real.sqrt_pos.mpr hc
  field_simp

end GammaMeasure.HexPeriod
