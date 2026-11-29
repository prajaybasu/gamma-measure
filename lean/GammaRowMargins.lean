module
public import GammaRowDimensions
public import GammaDiskInterpolation

/-! Uniform passage from the two strict disk-certificate margins at the minimum
Taylor order to separation at every admissible height. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real

/-- A logarithmic loss divided by the Taylor order is largest at the lower endpoint.
The argument uses only the tangent inequality for the logarithm. -/
theorem normalized_log_growth {x t u v s : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hs : 0 ≤ s)
    (growth : log v ≤ log u + s * log (t / x)) (small : s ≤ log u) :
    log v / t ≤ log u / x := by
  have ht := hx.trans_le hxt
  have ratio : 1 ≤ t / x := (one_le_div hx).mpr hxt
  have tangent := log_le_sub_one_of_pos (div_pos ht hx)
  have bound : log v ≤ log u + log u * (t / x - 1) :=
    growth.trans (add_le_add_right ((mul_le_mul_of_nonneg_left tangent hs).trans
      (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr ratio))) _)
  rw [div_le_div_iff₀ ht hx]
  have id : (log u + log u * (t/x-1))*x = log u*t := by field_simp; ring
  exact (mul_le_mul_of_nonneg_right bound hx.le).trans_eq id

/-- The dimension loss of the determinant is controlled after rounding the degree up. -/
theorem row_log_dimension {x t A a b : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 < b + 1) (rounded : a ≤ A * t)
    (small : 1 ≤ log ((A * x + 1) * (b + 1))) :
    log ((a+1)*(b+1)) / t ≤ log ((A*x+1)*(b+1)) / x := by
  have ht := hx.trans_le hxt
  have hu : 0 < (A*x+1)*(b+1) := mul_pos (by positivity) hb
  have hv : 0 < (a+1)*(b+1) := mul_pos (by positivity) hb
  apply normalized_log_growth hx hxt zero_le_one _ small
  rw [one_mul, ← log_mul hu.ne' (div_pos ht hx).ne']
  apply log_le_log hv
  rw [← mul_div_assoc, le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rounded hx.le) hb.le,
    mul_le_mul_of_nonneg_right hxt hb.le]

/-- The Hermite prefactor is exactly 2Nt². -/
theorem row_log_hermite {x t N : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hN : 0 < N)
    (small : 2 ≤ log (2 * N * x ^ 2)) :
    log (2*N*t^2) / t ≤ log (2*N*x^2) / x := by
  have ht := hx.trans_le hxt
  apply normalized_log_growth hx hxt (by norm_num : (0:ℝ) ≤ 2) _ small
  rw [log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 ht.ne'),
    log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 hx.ne'), log_pow, log_pow,
    log_div ht.ne' hx.ne']
  push_cast
  linarith

/-- A single formula covers the two charts: the horizontal logarithmic loss
is zero for the hexagonal chart and log(5/4) for the square chart. -/
theorem row_column_cost {x t τ H h b a A k z ell lx lc : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (htH : τ * H ≤ t)
    (hh : h ≤ H) (hb : 0 ≤ b) (hk : k ≤ t * z) (ha : a ≤ A * t)
    (hl : 0 ≤ ell) (hX : 0 ≤ lx) (hlc : 0 ≤ lc) :
    k*ell + a*lx + b*(h+lc) ≤ t*(z*ell + A*lx + b/τ + b*lc/x) := by
  have bh : b*h ≤ t*(b/τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh hτ.le).trans htH) hb]
  have last : b*lc ≤ t*(b*lc/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (mul_nonneg hb hlc)]
  nlinarith only [bh,last,mul_le_mul_of_nonneg_right hk hl,mul_le_mul_of_nonneg_right ha hX]

theorem row_determinant_cost {t d q Q Φ Φ₀ ρ h h₀ i L v : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hq : 0 ≤ q) (hcap : q ≤ Q)
    (positive₀ : 0 ≤ h₀) (positiveI : 0 ≤ i) (positiveV : 0 ≤ v)
    (late : Φ ≤ t * h) (early : Φ₀ ≤ t * h₀) (initial : ρ ≤ t * i) (dimension : log L ≤ t * v) :
    d*(Φ+q*Φ₀) + q*ρ + (1+q)*(d+1)/2*log L ≤
      t*(d*(h+Q*h₀) + Q*i + (1+Q)*(d+1)*v/2) := by
  have e := mul_le_mul_of_nonneg_left early hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positive₀))
  have a := mul_le_mul_of_nonneg_left initial hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positiveI))
  have b := mul_le_mul_of_nonneg_left dimension (by positivity : 0 ≤ (1+q)*(d+1)/2) |>.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hcap (by positivity :
        0 ≤ d+1)] :
      (1+q)*(d+1)/2 ≤ (1+Q)*(d+1)/2) (mul_nonneg ht positiveV))
  nlinarith only [a,b,mul_le_mul_of_nonneg_left (add_le_add late e) hd]

/-- Normalize the actual interpolation constant, including its prefactor,
against the smallest admissible Taylor order on a certificate row. -/
theorem uniform_diskG0 {ι : Type*} (I : Finset ι) (nodes : ι → ℂ)
    (r R₀ R₁ L S₁ S₂ x : ℝ) (t : ℕ)
    (hI : I.Nonempty) (hx : 0 < x) (hxt : x ≤ t) (ht : 0 < t)
    (small : 2 ≤ log (2 * (I.card : ℝ) * x ^ 2)) :
    log (diskG0 I nodes r R₀ R₁ L S₁ S₂ t) ≤
      t*(max (diskCardX I nodes r L R₀) (diskCardX I nodes r L R₁-diskGain I nodes r R₀ R₁) +
        S₁/2 + S₂/4 + log (2*(I.card:ℝ)*x^2)/x) := by
  classical
  rw [log_diskG0 _ _ _ _ _ _ _ _ _ hI ht]
  conv_rhs => rw [mul_add]
  apply add_le_add_right
  have bound := row_log_hermite hx hxt (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)) small
  have hpos : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  simpa [mul_comm] using (div_le_iff₀ hpos).mp bound

/-- The exact comparison used by the interval verifier. The two margins have
one common log 3 reserve; the determinant has three positive summands. -/
theorem separation_from_disk_margins
    {t x H c S δ P cost gain growth err₀ err₁ M G E₀ E₁ : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hc : 0 < c) (height : t ≤ c * H) (hS : 0 ≤ S)
    (distance : 0 ≤ δ)
    (det : exp (-P) ≤ exp (-gain * t) * M + δ * (G * E₀ + E₁))
    (hP : P ≤ t * cost) (outer : M ≤ exp (t * growth))
    (early : G * E₀ ≤ exp (t * err₀)) (late : E₁ ≤ exp (t * err₁))
    (margin₁ : cost + growth + log 3 / x < gain)
    (margin₂ : cost + max err₀ err₁ + log 3 / x < S / c) :
    exp (-S*H) < δ := by
  by_contra! close
  have ht := hx.trans_le hxt
  have reserve : log 3 ≤ t*(log 3/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]
  have scaled : t*(S/c) ≤ S*H := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right height hS]
  have third {v : ℝ} (hv : v < -P-log 3) : exp v < exp (-P)/3 := by
    calc exp v < exp (-P - log 3) := exp_lt_exp.mpr hv
         _ = exp (-P)/3 := by rw [exp_sub, exp_log (by norm_num : (0:ℝ)<3)]
  have out : exp (-gain*t)*M < exp (-P)/3 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left outer (exp_pos _).le)
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₁ ht]
  have errors {y e : ℝ} (up : y ≤ exp (t*e)) (lemax : e ≤ max err₀ err₁) :
      δ*y < exp (-P)/3 := by
    apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left up distance).trans
      (mul_le_mul_of_nonneg_right close (exp_pos _).le))
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₂ ht, mul_le_mul_of_nonneg_left lemax ht.le]
  have a := errors early (le_max_left _ _)
  have b := errors late (le_max_right _ _)
  rw [mul_add] at det
  linarith

end GammaMeasure
