module
public import GammaPhysicalDeterminant
public import GammaRowMargins

/-! Scalar exponential budgets for the actual entries. The denominator x
is the least Taylor order on a height ray. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real

def xFactor (hex : Bool) : ℝ := if hex then 1 else 5/4

theorem xFactor_one (hex : Bool) : 1 ≤ xFactor hex := by cases hex <;> norm_num [xFactor]

def heightRate (hex : Bool) (M b : ℕ) (τ A x z : ℝ) :=
  z*(log 4+1.03883*(1+log b))+A*log (xFactor hex)+b/τ+b*log (3*((M:ℝ)+4))/x

theorem normalized_entry_height (hex : Bool) {M b a k : ℕ} {τ A H x t z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (hH : τ * H ≤ t) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) (ha : (a : ℝ) ≤ A * t) :
    entryHeight hex a b M k H ≤ t*heightRate hex M b τ A x z := by
  have mx : 1≤3*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have lx : (if hex then 0 else log (5/4)) = log (xFactor hex) := by cases hex <;> simp [xFactor]
  unfold entryHeight heightRate
  rw [lx]
  apply row_column_cost hx hxt hτ hH le_rfl (by positivity) hk ha _ (log_nonneg (xFactor_one
      hex)) (log_nonneg mx)
  have : 0≤log (b:ℝ) := log_nonneg (by exact_mod_cast hb)
  linarith [log_nonneg (by norm_num : (1:ℝ)≤4)]

/-- Each fixed positive cost is paid at the smallest order x. -/
theorem fixed_cost_le {t x C : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hc : 0 ≤ C) : C ≤ t*(C/x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith [mul_le_mul_of_nonneg_right hxt hc]

def initialRate (hex : Bool) (M b : ℕ) (A x : ℝ) :=
  log 4+A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/x

theorem normalized_entry_norm (hex : Bool) {M b a k : ℕ} {A x t : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hk : (k : ℝ) ≤ t) (ha : (a : ℝ) ≤ A * t) :
    entryNorm hex a b M k ≤ exp (t*initialRate hex M b A x) := by
  have xf := (zero_lt_one.trans_le (xFactor_one hex))
  have K : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Kpos := zero_lt_one.trans_le K
  change 4^k*(xFactor hex^a*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  unfold initialRate
  have j := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg K))
  nlinarith only [j,mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤4))]

def sigmaRate (b : ℕ) (A x V : ℝ) := (2*A+b/x)*V

theorem normalized_sigma_cost {a b : ℕ} {A x t V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) : ((2 * a + b : ℕ) : ℝ) * V ≤ t * sigmaRate b A x V := by
  have h := fixed_cost_le hx hxt (Nat.cast_nonneg b)
  unfold sigmaRate
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right ha hV,mul_le_mul_of_nonneg_right h hV]

def outerRate (b : ℕ) (A x R V : ℝ) := sigmaRate b A x V+A*log 3+b*log (1+2*R)/x

theorem normalized_outer_bound {a b : ℕ} {A x t R V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hR : 0 ≤ R) (hV : 0 ≤ V) :
    (exp V)^(2*a+b)*3^a*(1+2*R)^b ≤ exp (t*outerRate b A x R V) := by
  have Rpos : 0<1+2*R := by linarith
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp]
  unfold outerRate
  have c := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg (by linarith :
      1≤1+2*R)))
  nlinarith only [c,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (by norm_num : (1:ℝ)≤3))]

def commonErrorRate (hex : Bool) (M b : ℕ) (A x V : ℝ) :=
  sigmaRate b A x V + A*log (xFactor hex) +
    (log (8/7)+log b+b*log (4*((M:ℝ)+4)))/x

theorem normalized_entry_error (hex : Bool) {M b a k : ℕ} {A x t V z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) :
    entryError hex a b M k (exp V) ≤ exp (t*(z*log 64+commonErrorRate hex M b A x V)) := by
  have B : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Bpos := zero_lt_one.trans_le B
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have xf := zero_lt_one.trans_le (xFactor_one hex)
  change 8/7*64^k*exp V^(2*a+b)*(xFactor hex^a*(b:ℝ)*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow,log_exp]
  unfold commonErrorRate
  have f := fixed_cost_le hx hxt (add_nonneg (add_nonneg
    (log_nonneg (by norm_num : (1:ℝ)≤8/7)) (log_nonneg (by exact_mod_cast hb : (1:ℝ)≤ b)))
    (mul_nonneg (Nat.cast_nonneg b) (log_nonneg B)))
  nlinarith only [f,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤64))]
end GammaMeasure
