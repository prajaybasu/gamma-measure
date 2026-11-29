module
public import GammaAnalyticIdentification
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Gaussian growth of sigma from the classical Jacobi theta representation.
The scalar inequalities on the nome and the period are also checked by the disk certificate. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex Filter Finset
open scoped Topology

theorem lattice_gaussian (a u : ℝ) (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a*((n:ℝ)+u)^2)) ∧
    ∑' n : ℤ, Real.exp (-a*((n:ℝ)+u)^2) ≤ 2/(1-Real.exp (-a)) := by
  let e := Equiv.addRight (-⌊u⌋)
  let f (n : ℤ) := Real.exp (-a*((n:ℝ)+u)^2)
  let g (n : ℤ) := f (e n)
  have low := Int.floor_le u
  have high := Int.lt_floor_add_one u
  have q₀ := (Real.exp_pos (-a)).le
  have q₁ : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have major := summable_geometric_of_lt_one q₀ q₁
  have bound (n : ℕ) : g n ≤ Real.exp (-a)^n ∧ g (-(n+1 : ℤ)) ≤ Real.exp (-a)^n := by
    change Real.exp (-a*((((n:ℤ)+ -⌊u⌋:ℤ):ℝ)+u)^2) ≤ _ ∧
      Real.exp (-a*((((-(n+1:ℤ))+ -⌊u⌋:ℤ):ℝ)+u)^2) ≤ _
    simp only [Int.cast_add,Int.cast_neg,Int.cast_natCast,
      Int.cast_one,← Real.exp_natCast_mul,Real.exp_le_exp]
    have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by nlinarith [Nat.le_mul_self n])
    constructor <;> apply mul_le_mul_of_nonpos_left _ (by linarith : -a≤0) |>.trans_eq (mul_comm
        _ _)
    · nlinarith [sq_nonneg (u-⌊u⌋),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr low)]
    · nlinarith [sq_nonneg ((⌊u⌋:ℝ)+1-u),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr
        high.le)]
  have plus : Summable (fun n : ℕ => g n) := major.of_nonneg_of_le (fun n =>
    (Real.exp_pos _).le) (fun n => (bound n).1)
  have minus : Summable (fun n : ℕ => g (-(n+1:ℤ))) := major.of_nonneg_of_le (fun n =>
    (Real.exp_pos _).le) (fun n => (bound n).2)
  have gs := Summable.of_nat_of_neg_add_one plus minus
  refine ⟨(e.summable_iff).mp gs,?_⟩
  change ∑' n, f n ≤ _
  rw [← e.tsum_eq f]
  change ∑' n, g n ≤ _
  rw [tsum_of_nat_of_neg_add_one plus minus]
  have p := plus.tsum_le_tsum (fun n => (bound n).1) major
  have m := minus.tsum_le_tsum (fun n => (bound n).2) major
  rw [tsum_geometric_of_lt_one q₀ q₁] at p m
  linarith [show (2:ℝ)/(1-Real.exp (-a)) = 2*(1-Real.exp (-a))⁻¹ by ring]

def jacobiTerm (τ w : ℂ) (n : ℤ) : ℂ :=
  I * (-1:ℂ)^n * Complex.exp (I*(Real.pi:ℂ)*τ*((n:ℂ)+1/2)^2 + 2*I*((n:ℂ)+1/2)*w)

theorem jacobiTerm_norm (τ w : ℂ) (n : ℤ) :
    ‖jacobiTerm τ w n‖ =
      Real.exp (-Real.pi*τ.im*((n:ℝ)+1/2)^2-2*((n:ℝ)+1/2)*w.im) := by
  simp only [jacobiTerm,norm_mul,norm_I,norm_zpow,norm_neg,norm_one,one_zpow,one_mul,
    Complex.norm_exp,Complex.add_re]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem theta_series_bound (τ w : ℂ) (hτ : 0 < τ.im) :
    ‖∑' n : ℤ, jacobiTerm τ w n‖ ≤
      Real.exp (w.im^2/(Real.pi*τ.im))*(2/(1-Real.exp (-Real.pi*τ.im))) := by
  let a := Real.pi*τ.im
  have ha : 0<a := mul_pos Real.pi_pos hτ
  have eqn (n : ℤ) : ‖jacobiTerm τ w n‖ =
      Real.exp (w.im^2/a)*Real.exp (-a*((n:ℝ)+(1/2+w.im/a))^2) := by
    rw [jacobiTerm_norm,← Real.exp_add]; congr 1; dsimp only [a]; field_simp
        [Real.pi_ne_zero,hτ.ne']; ring
  obtain ⟨hs,hb⟩ := lattice_gaussian a (1/2+w.im/a) ha
  have hnorm : Summable (fun n => ‖jacobiTerm τ w n‖) := by
    simpa only [eqn] using hs.mul_left (Real.exp (w.im^2/a))
  apply (norm_tsum_le_tsum_norm hnorm).trans
  simp_rw [eqn]
  rw [tsum_mul_left]
  simpa only [a,neg_mul] using mul_le_mul_of_nonneg_left hb (Real.exp_pos (w.im^2/a)).le

/-- Lower bound for the finite products in the modulus of Jacobi's derivative
formula. The phase of the nome may be arbitrary. -/
theorem theta_partial_product (w : ℂ) (r : ℝ) (hr : ‖w‖ = r) (hr₁ : r < 1) (n : ℕ) :
    1-3*r/(1-r) ≤ ∏ k ∈ range n, ‖1-w^(k+1)‖^3 := by
  have h₀ : 0 ≤ r := hr ▸ norm_nonneg _
  let P (k : ℕ) := ∏ j ∈ range k, ‖1-w^(j+1)‖^3
  have g (k : ℕ) : 1-3*r*(1-r^k)/(1-r) ≤ P k := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have hq := pow_nonneg h₀ (k+1)
      have hq' : r^(k+1) ≤ 1 := pow_le_one₀ h₀ hr₁.le
      have tri : 1-r^(k+1) ≤ ‖1-w^(k+1)‖ := by
        have h := norm_sub_norm_le (1:ℂ) (w^(k+1))
        simpa [norm_pow,hr] using h
      have cube := pow_le_pow_left₀ (sub_nonneg.mpr hq') tri 3
      have fac : 1-3*r^(k+1) ≤ (1-r^(k+1))^3 := by
        nlinarith [mul_nonneg (sq_nonneg (r^(k+1))) (show 0 ≤ 3-r^(k+1) by linarith)]
      have rk : 0 ≤ 3*r*(1-r^k)/(1-r) := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
          (pow_le_one₀ (n:=k) h₀ hr₁.le))) (by linarith)
      have id : 3*r*(1-r^(k+1))/(1-r) = 3*r*(1-r^k)/(1-r)+3*r^(k+1) := by
        rw [pow_succ]; field_simp [sub_ne_zero.mpr hr₁.ne']; ring
      rw [id,show P (k+1)=P k*‖1-w^(k+1)‖^3 by simp [P,prod_range_succ]]
      by_cases small : 0 ≤ 1-3*r*(1-r^k)/(1-r)
      · have hmul := (mul_le_mul_of_nonneg_left (fac.trans cube) small).trans
          (mul_le_mul_of_nonneg_right ih (pow_nonneg (norm_nonneg _) 3))
        nlinarith [mul_nonneg rk hq]
      · exact (by linarith : 1-(3*r*(1-r^k)/(1-r)+3*r^(k+1)) ≤ 0).trans (by dsimp [P]; positivity)
  apply le_trans _ (g n)
  have d := div_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤3 by
    norm_num) h₀) (pow_nonneg h₀ n)) (sub_nonneg.mpr hr₁.le)
  linarith only [show 3*r*(1-r^n)/(1-r)=3*r/(1-r)-3*r*r^n/(1-r) by ring,d]

/-- The only analytic inputs are the sigma–theta identity in the full-period
normalization and Jacobi's product for the modulus of the derivative at zero. -/
theorem sigma_growth_from_theta (L : PeriodPair) (ω : ℝ) (τ den : ℂ)
    (hω : 0 < ω) (hτ : 0 < τ.im)
    (theta : ∀ z : ℂ, LSG.Weierstrass.sigma L z =
      (ω/(Real.pi:ℂ))*Complex.exp (((Real.pi/(2*τ.im*ω^2):ℝ):ℂ)*z^2)*
        (∑' n : ℤ, jacobiTerm τ ((Real.pi:ℂ)*z/ω) n)/den)
    (product : Tendsto
      (fun N : ℕ => (2*Real.exp (-Real.pi*τ.im/4))*
        ∏ k ∈ range N, ‖1-(Complex.exp (2*I*(Real.pi:ℂ)*τ))^(k+1)‖^3) atTop (𝓝 ‖den‖))
    (numer : 2/(1-Real.exp (-Real.pi*τ.im)) < 3)
    (denom : 1/2 < (2*Real.exp (-Real.pi*τ.im/4))*
        (1-3*Real.exp (-2*Real.pi*τ.im)/(1-Real.exp (-2*Real.pi*τ.im))))
    (period : 6*ω/Real.pi < 8) (z : ℂ) :
    ‖LSG.Weierstrass.sigma L z‖ ≤ 8*Real.exp (Real.pi/(2*τ.im*ω^2)*‖z‖^2) := by
  let B := Real.pi/(2*τ.im*ω^2)
  let w := (Real.pi:ℂ)*z/ω
  have nome : ‖Complex.exp (2*I*(Real.pi:ℂ)*τ)‖=Real.exp (-2*Real.pi*τ.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re,Complex.mul_im]
  have ds : 1/2 < ‖den‖ := by
    apply denom.trans_le (ge_of_tendsto' product _)
    intro n
    apply mul_le_mul_of_nonneg_left (theta_partial_product _ _ nome _ n) (by positivity)
    exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hτ])
  have wi : w.im= Real.pi*z.im/ω := by
    simp only [div_eq_mul_inv, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        inv_im, neg_zero, normSq_ofReal, mul_inv_rev, mul_zero, add_zero, inv_re,
        zero_add, mul_eq_mul_left_iff, mul_eq_zero, Real.pi_ne_zero, false_or, w]
    left
    field_simp [hω.ne']
  have ex : ((B:ℂ)*z^2).re + w.im^2/(Real.pi*τ.im) = B*‖z‖^2 := by
    rw [wi,Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    dsimp only [B]
    field_simp [Real.pi_ne_zero,hτ.ne',hω.ne']; ring
  have outer := theta_series_bound τ w hτ
  have up := outer.trans (mul_le_mul_of_nonneg_left numer.le (Real.exp_pos _).le)
  rw [theta,norm_div,norm_mul,norm_mul,Complex.norm_exp]
  change ‖(ω:ℂ)/(Real.pi:ℂ)‖ * Real.exp ((B:ℂ)*z^2).re * ‖∑' n, jacobiTerm τ w n‖ / ‖den‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hω,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ (by linarith : 0<‖den‖)).mpr
  have non := mul_nonneg (div_nonneg hω.le Real.pi_pos.le) (Real.exp_pos ((B:ℂ)*z^2).re).le
  have h := mul_le_mul_of_nonneg_left up non
  calc
    _ ≤ _ := h
    _ = (3*ω/Real.pi)*Real.exp (B*‖z‖^2) := by rw [← ex,Real.exp_add]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 3*ω/Real.pi ≤ 8*‖den‖ by
        linarith only [ds, period, show 6 * ω / Real.pi =
            2 * (3 * ω / Real.pi) by ring]) (Real.exp_pos (B * ‖z‖ ^ 2)).le
      linarith only [h,show (8:ℝ)*‖den‖*Real.exp (B*‖z‖^2)=8*Real.exp (B*‖z‖^2)*‖den‖ by ring]

end GammaMeasure
