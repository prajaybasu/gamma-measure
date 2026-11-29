module
public import GammaUniformDisk
public import GammaReleaseEndpoint
import all GammaDiskCells
import all GammaDegreeCoverage
public import Mathlib.Data.Nat.Sqrt

/-! A single disk shape as a function of the degree. The two analytic margin
inequalities are hypotheses of the effective estimates in this file. -/
@[expose] public noncomputable section
open Real Finset
namespace GammaMeasure.UniformLaw

def scale (d : ℕ) : ℕ := max 48 ((d - 1).sqrt + 1)
def degreeCap (hex : Bool) : ℕ := if hex then 45000000000 else 70000000000
def slopeFactor (hex : Bool) : ℕ := if hex then 16100 else 15200

theorem scale_bounds (d D : ℕ) (h : 1 ≤ d) (cap : d ≤ D) :
    48 ≤ scale d ∧ scale d ≤ scale D ∧ d ≤ (scale d)^2 ∧
      (scale d)^3 ≤ max (48^3) (scale D + 7) * d := by
  let m := (d - 1).sqrt
  have lo : m^2 < d := by
    have bound : m^2 ≤ d - 1 := Nat.sqrt_le' _
    omega
  have hi : d ≤ (m+1)^2 := by
    have bound : d - 1 < (m+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have mono : scale d ≤ scale D :=
    max_le_max_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
  have small := le_max_left 48 (m + 1)
  have large := le_max_right 48 (m + 1)
  refine ⟨small, mono, hi.trans (Nat.pow_le_pow_left large _), ?_⟩
  by_cases hm : m + 1 ≤ 48
  · rw [show scale d = 48 from max_eq_left hm]
    exact (Nat.le_mul_of_pos_right _ h).trans
      (Nat.mul_le_mul_right d (le_max_left _ _))
  · have eqn : scale d = m+1 := max_eq_right (by omega)
    have md : m ≤ d := by nlinarith only [lo, Nat.le_mul_self m]
    have hmD : m ≤ scale D := by omega
    have cube : (m+1)^3 ≤ (m+7)*d := by
      nlinarith only [lo, md, h, Nat.mul_le_mul_left m lo.le]
    rw [eqn]
    have bound : m+7 ≤ max (48^3) (scale D+7) :=
      (by omega : m+7 ≤ scale D+7).trans (le_max_right _ _)
    exact cube.trans (Nat.mul_le_mul_right d bound)

def cell (hex : Bool) (d : ℕ) : DiskCell :=
  let t := scale d
  let M := 36*t+1
  let W := 40*t+1
  let I := diskColumns hex M W
  ⟨d, d, M, W, 54*M, 18, 40, 8*t, slopeFactor hex*t^3, I.card,
    (∑ i ∈ I, diskEnergy hex i.1 i.2).toNat, (∑ i ∈ I, ordinate hex i.2).natAbs⟩

private theorem cardinal (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    2 ≤ (diskColumns hex (36*t+1) (40*t+1)).card := by
  have fits : (2*(8*t)+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by
    nlinarith [Nat.le_mul_self t]
  have inc := strip_disk_lower hex (18*t) (8*t) (40*t+1) fits
  simp only [← Nat.mul_assoc] at inc
  norm_num at inc
  nlinarith [inc]

private theorem energy_pos (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    0 < ∑ i ∈ diskColumns hex (36*t+1) (40*t+1), diskEnergy hex i.1 i.2 := by
  let I := diskColumns hex (36*t+1) (40*t+1)
  have w : (3 : ℤ) ≤ ((40*t+1 : ℕ) : ℤ) := by omega
  have mem : ((1,0) : ℤ × ℤ) ∈ I := by
    simp only [I, diskColumns, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by simp; omega, by simp; omega⟩⟩, ?_, ?_⟩
    · cases hex <;> decide
    · have w2 : (3:ℤ)^2 ≤ ((40*t+1 : ℕ) : ℤ)^2 := by nlinarith
      have low : diskEnergy hex 1 0 ≤ 12 := by cases hex <;> decide
      exact low.trans (by nlinarith)
  have nonneg (i : ℤ × ℤ) : 0 ≤ diskEnergy hex i.1 i.2 := by
    unfold diskEnergy
    cases hex <;> positivity
  have le := Finset.single_le_sum (f := fun i : ℤ × ℤ => diskEnergy hex i.1 i.2)
    (fun i _ => nonneg i) mem
  exact lt_of_lt_of_le (by cases hex <;> decide : 0 < diskEnergy hex 1 0) le

theorem valid (hex : Bool) (d : ℕ) (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (cell hex d).valid = true := by
  obtain ⟨ht, bound, _, _⟩ := scale_bounds d (degreeCap hex) hd cap
  have top : scale (degreeCap hex) ≤ 264576 := by
    cases hex <;> simp only [degreeCap, Bool.false_eq_true, ↓reduceIte, scale, max_le_iff]
    all_goals
      constructor
      · norm_num
      · apply Nat.succ_le_of_lt
        rw [Nat.sqrt_lt']
        decide
  have hc := cardinal hex (scale d) ht
  have he := energy_pos hex (scale d) ht
  have hs : 0 < slopeFactor hex*(scale d)^3 := by
    have : 0 < slopeFactor hex := by cases hex <;> decide
    positivity
  simp only [DiskCell.valid, cell, Bool.and_eq_true, beq_iff_eq]
  repeat' apply And.intro
  all_goals try apply decide_eq_true
  all_goals first | exact hs | omega

/-- The two unresolved inequalities, stated for the actual node set in each degree. -/
structure Budgets (hex : Bool) : Prop where
  contraction : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + c.growth hex + log 3 / c.x < c.gain hex
  separation : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + (max (c.hermite hex + log 64) (c.V*log 64) + c.common hex) +
      log 3 / c.x < c.slope / (c.jetScale + 1/1000000 : ℝ)

theorem margins {hex : Bool} (bud : Budgets hex) {d : ℕ} (lo : 1 ≤ d)
    (hi : d ≤ degreeCap hex) : (cell hex d).Margins hex := by
  let c := cell hex d
  have ok := valid hex d lo hi
  have ⟨dim,ord⟩ := DiskCell.size_bounds_of_valid c ok
  have nc : 2 ≤ (c.I hex).card := cardinal hex _ (le_max_left ..)
  refine ⟨nc, ?_, ?_, bud.contraction d lo hi, bud.separation d lo hi⟩
  · exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  · have n : (2:ℝ) ≤ (c.I hex).card := by exact_mod_cast nc
    rw [Real.le_log_iff_exp_le (by positivity), show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    have bound : Real.exp 1 * Real.exp 1 ≤ 9 := by
      nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
    nlinarith [sq_nonneg (c.x-10), mul_le_mul_of_nonneg_right n (sq_nonneg c.x)]

def slopeCap (hex : Bool) : ℕ := slopeFactor hex * max (48^3) (scale (degreeCap hex)+7)

theorem pair {hex : Bool} (data : DiskThetaInput hex) (primes : PrimeEstimate)
    (bud : Budgets hex) : PeriodPairSeparation (degreeCap hex) (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
      (slopeCap hex) := by
  intro F nf α d H dim cap high height
  have lo := Module.finrank_pos.trans_le dim
  have sep := separation_of_cell_margins hex (cell hex d) (valid hex d lo cap)
    (margins bud lo cap) data primes F α H dim high height
  apply le_trans _ sep
  apply Real.exp_le_exp.mpr
  have rate : slopeFactor hex*(scale d)^3 ≤ slopeCap hex*d := by
    rw [slopeCap, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (scale_bounds d _ lo cap).2.2.2
  have rate' : ((cell hex d).slope : ℝ) ≤ (slopeCap hex : ℝ)*d := by exact_mod_cast rate
  change -((slopeCap hex : ℝ)*d*H) ≤ -((cell hex d).slope:ℝ)*H
  nlinarith [mul_le_mul_of_nonneg_right rate' (by linarith : 0 ≤ H)]


private theorem scale_at_cap (hex : Bool) :
    scale (degreeCap hex) = if hex then 212133 else 264576 := by
  cases hex <;> simp only [scale, degreeCap, Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply le_antisymm
    · apply max_le (by decide)
      apply Nat.succ_le_of_lt
      rw [Nat.sqrt_lt']
      decide
    · apply le_trans _ (le_max_right ..)
      exact Nat.succ_le_succ ((Nat.le_sqrt').2 (by decide))

private theorem slope_at_cap (hex : Bool) :
    slopeCap hex = if hex then 3415454000 else 4021661600 := by
  rw [slopeCap, scale_at_cap]
  cases hex <;> norm_num [slopeFactor]

theorem quarter_effective (theta : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (bud : Budgets false)
    (p : ℤ) (q : ℕ) (red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| := by
  have h := pair theta primes bud
  rw [slope_at_cap] at h
  have sep := separation_from_period_pair 70000000000 true quarterXi (Real.Gamma (1/4))
    39049149593 4021661600 (by norm_num) root_height_comparison h
  apply concrete_conversion 70000000000 4021661600 4021701817 4 39049149593 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
    quarter_inputs.2.le diaz (sep p q red pos high)

theorem third_effective (theta : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (bud : Budgets true)
    (p : ℤ) (q : ℕ) (red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| := by
  have h := pair theta primes bud
  rw [slope_at_cap] at h
  have sep := separation_from_period_pair 45000000000 false thirdXi (Real.Gamma (1/3))
    32496560409 3415454000 (by norm_num) root_height_comparison h
  apply concrete_conversion 45000000000 3415454000 3415488155 3 32496560409 _ _ _ _ _ false
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) third_inputs.1.1 third_inputs.1.2
    third_inputs.2.le diaz (sep p q red pos high)

theorem quarter_exponent (theta : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (bud : Budgets false) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀ := 1000000) quarter_inputs.2 (by norm_num) _ ε he
  intro a q red pos high
  rw [abs_sub_comm]
  exact quarter_effective theta primes diaz bud a q red pos high

theorem third_exponent (theta : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (bud : Budgets true) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀ := 1000000) third_inputs.2 (by norm_num) _ ε he
  intro a q red pos high
  rw [abs_sub_comm]
  exact third_effective theta primes diaz bud a q red pos high

end GammaMeasure.UniformLaw
