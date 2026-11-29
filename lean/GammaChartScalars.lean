module
public import GammaChartMatrix
public import GammaDiskDifferences

/-! Elementary bounds for the two real periods and the Jacobi product. -/

@[expose] public noncomputable section
namespace GammaMeasure
open Real

private theorem gamma_chord (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Gamma (a * x + b * y) ≤ a * Gamma x + b * Gamma y :=
  convexOn_Gamma.2 (x := x) (y := y) hx hy ha hb hs

private theorem gamma_lower_chord {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    1 ≤ (1 + x * (1 - x)) * x * Gamma x := by
  have h := gamma_chord (x + 1) (x + 1 + 1) x (1 - x)
    (by linarith) (by linarith) hx.le (by linarith) (by ring)
  rw [show x * (x + 1) + (1 - x) * (x + 1 + 1) = 2 by ring,
    show Gamma 2 = 1 by simp,
    Gamma_add_one (by linarith : x + 1 ≠ 0), Gamma_add_one hx.ne'] at h
  linarith only [h]

private theorem gamma_upper_chord {x : ℝ} (hx : 0 < x) (hu : x ≤ 1 / 2) :
    x * Gamma x ≤ 1 - 2 * x + x * sqrt π := by
  have h := gamma_chord 1 (1 / 2 + 1) (1 - 2 * x) (2 * x)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  rw [show (1 - 2 * x) * 1 + 2 * x * (1 / 2 + 1) = x + 1 by ring,
    Gamma_add_one hx.ne', Gamma_one, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Gamma_one_half_eq] at h
  linarith only [h]

theorem chart_period_bounds (hex : Bool) :
    2 ≤ chartOmega hex ∧ 6 * chartOmega hex / π < 8 := by
  have sp := Real.sq_sqrt Real.pi_pos.le
  have s2 := Real.sq_sqrt (show 0 ≤ 2 * π by positivity)
  have upper : sqrt π < 9 / 5 := by nlinarith [pi_lt_d4, sqrt_nonneg π]
  cases hex
  · change 2 ≤ Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π)) ∧ _
    change _ ∧ 6 * (Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π))) / π < 8
    have lo := gamma_lower_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have g1 : (33 / 10 : ℝ) ≤ Gamma (1 / 4) := by linarith
    have g2 : Gamma (1 / 4) ≤ 4 := by linarith
    have z1 : 2 < sqrt (2 * π) := by nlinarith [sqrt_nonneg (2 * π), pi_gt_three]
    have z2 : sqrt (2 * π) < 13 / 5 := by nlinarith [pi_lt_d4]
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 2]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 2,
        mul_lt_mul_of_pos_left z1 pi_pos, pi_gt_three]
  · change 2 ≤ Gamma (1 / 3) ^ 3 / (2 * π) ∧ _
    change _ ∧ 6 * (Gamma (1 / 3) ^ 3 / (2 * π)) / π < 8
    have lo := gamma_lower_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have g1 : (12 / 5 : ℝ) ≤ Gamma (1 / 3) := by linarith
    have g2 : Gamma (1 / 3) ≤ 14 / 5 := by linarith
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 3, pi_lt_d4]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le 2]

theorem spacing_bounds (hex : Bool) :
    3 / 4 ≤ latticeSpacing hex ∧ latticeSpacing hex ≤ 1 := by
  cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
  · norm_num
  · constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]

theorem theta_product_scalars {s : ℝ} (hs : 3 / 4 ≤ s) (hu : s ≤ 1) :
    2 / (1 - exp (-π * s)) < 3 ∧
      1 / 2 < 2 * exp (-π * s / 4) * (1 - 3 * exp (-2 * π * s) /
        (1 - exp (-2 * π * s))) := by
  have hp : 2 < π * s := by nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le, pi_gt_three]
  have hm : exp (-π * s) < 1 / 3 := by
    rw [neg_mul, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (π * s)]
  have hq : exp (-2 * π * s) < 1 / 16 := by
    rw [show -2 * π * s = -(2 * π * s) by ring, exp_neg,
      inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have h4 : 16 < exp 4 := by
      calc
        (16 : ℝ) = 2 ^ 4 := by norm_num
        _ < exp 1 ^ 4 := pow_lt_pow_left₀ exp_one_gt_two (by norm_num) (by norm_num)
        _ = exp 4 := by simp
    nlinarith [exp_lt_exp.mpr (show 4 < 2 * π * s by linarith)]
  have hw : 1 / 3 < exp (-π * s / 4) := by
    rw [show -π * s / 4 = -(π * s / 4) by ring, exp_neg]
    apply (lt_inv_comm₀ (by norm_num) (exp_pos _)).2
    have h := exp_lt_exp.mpr (show π * s / 4 < 1 by
      nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le, pi_lt_four])
    norm_num
    exact h.trans exp_one_lt_three
  have frac : 3 * exp (-2 * π * s) / (1 - exp (-2 * π * s)) < 1 / 5 :=
    (div_lt_iff₀ (by linarith)).2 (by linarith)
  constructor
  · exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  · nlinarith [mul_lt_mul_of_pos_left (show (4 : ℝ) / 5 <
      1 - 3 * exp (-2 * π * s) / (1 - exp (-2 * π * s)) by linarith only [frac])
      (exp_pos (-π * s / 4))]

end GammaMeasure
