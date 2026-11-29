module
public import GammaAnalyticRows
public import GammaExtrapolation

/-! The outer-circle estimate for the entire elliptic interpolation vector. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex LSG.Weierstrass

theorem outer_monomial_bound (L : PeriodPair) (θ z : ℂ) {a b i j : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) {R W : ℝ} (hz : ‖z‖ ≤ R)
    (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W) (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) :
    ‖entireMonomial L θ a b i j z‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  have hR := (norm_nonneg z).trans hz
  have hs := outer z (by linarith)
  have d (k : ℕ) := normalized_jet_at_node k (F := sigma L) (z := z)
    (differentiable_sigma L).differentiableOn.diffContOnCl (by linarith : ‖z‖+1 ≤ R+1) outer
  have h1 : ‖deriv (sigma L) z‖ ≤ W := by simpa using d 1
  have h2 : ‖deriv (deriv (sigma L)) z‖ ≤ 2*W := by
    have two := d 2
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at two
    simpa [iteratedDeriv_succ, mul_comm] using two
  have x : ‖deriv (sigma L) z^2 - sigma L z*deriv (deriv (sigma L)) z‖ ≤ 3*W^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_mul]
    nlinarith [mul_le_mul hs h2 (norm_nonneg _) hW, pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have y : ‖(deriv (sigma L) z-θ*z*sigma L z)/I‖ ≤ (1+2*R)*W := by
    rw [norm_div,norm_I,div_one]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    have hp := mul_le_mul (mul_le_mul hθ hz (norm_nonneg _) (by norm_num)) hs
      (norm_nonneg _) (by positivity)
    linarith
  have deg : 2*a+b-2*i-j + 2*i+j=2*a+b := by omega
  unfold entireMonomial
  simp only [norm_mul,norm_pow] at *
  calc
    _ ≤ W^(2*a+b-2*i-j)*(3*W^2)^i*((1+2*R)*W)^j :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (pow_le_pow_left₀
          (norm_nonneg _) x _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) y _) (by positivity)
            (by positivity)
    _ = W^(2*a+b)*3^i*(1+2*R)^j := by
      rw [mul_pow,mul_pow,← pow_mul]
      conv_rhs => rw [← deg,pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by
        positivity))
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*R) hj) (by positivity) (by positivity)

theorem euclidean_norm_of_component_bounds {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℂ ι) {B : ℝ} (hB : 0 ≤ B) (components : ∀ i, ‖f i‖ ≤ B) :
    ‖f‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  have squares := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg (f i)) (components i) 2)
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) f] at squares
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at squares
  have bound : 0 ≤ Real.sqrt (Fintype.card ι) * B := by positivity
  have sq : (Real.sqrt (Fintype.card ι) * B)^2 = Fintype.card ι * B^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith

end GammaMeasure
