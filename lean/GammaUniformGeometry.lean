module
public import GammaUniformArea
public import GammaUniformTails

/-! Degree-independent envelopes for the actual node count and both disk moments. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset

def innerClip (hex : Bool) := 20 + (1/2 - padding hex)/48
def outerClip (hex : Bool) := 20 + (51/100 + padding hex)/48
def innerHeight (hex : Bool) := 18*latticeSpacing hex
def outerHeight (hex : Bool) :=
  innerHeight hex + (latticeSpacing hex/2 + rowOffset hex)/48

private theorem area_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipArea (t*R) (t*h) = t^2 * clipArea R h := by
  unfold clipArea
  rw [mul_div_mul_left _ _ ht.ne']
  ring

private theorem moment_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipMoment (t*R) (t*h) = t^4 * clipMoment R h := by
  unfold clipMoment
  rw [mul_div_mul_left _ _ ht.ne']
  ring

private theorem clip_bounds (hex : Bool) :
    1/2 ≤ padding hex ∧ padding hex ≤ 1 ∧
    0 < innerClip hex ∧ 0 < outerClip hex ∧
    0 ≤ innerHeight hex ∧ innerHeight hex ≤ innerClip hex ∧
    0 ≤ outerHeight hex ∧ outerHeight hex ≤ outerClip hex := by
  have v := spacing_pos hex
  have vu := (spacing_bounds hex).2
  have off : 0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
    cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2)
  have pos := sqrt_nonneg (1+latticeSpacing hex^2)
  have bound := pow_le_pow_left₀ v.le vu 2
  unfold padding innerClip outerClip outerHeight innerHeight
  unfold padding
  constructor
  · nlinarith [sq_nonneg (latticeSpacing hex)]
  constructor
  · nlinarith
  repeat' apply And.intro
  all_goals nlinarith [off.1,off.2,sq_nonneg (latticeSpacing hex)]

/-- The same two clipped regions control every degree-dependent disk.
No list of nodes or list of degree intervals occurs in these estimates. -/
theorem scaled_geometry (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    let v := latticeSpacing hex
    let A₀ := clipArea (innerClip hex) (innerHeight hex)
    let A₁ := clipArea (outerClip hex) (outerHeight hex)
    let I₁ := clipMoment (outerClip hex) (outerHeight hex)
    (t:ℝ)^2*A₀ ≤ I.card*v ∧ I.card*v ≤ (t:ℝ)^2*A₁ ∧
      v * (∑ i ∈ I, ‖columnNode hex 1 i‖^2) ≤ (t:ℝ)^4*I₁ := by
  intro I v A₀ A₁ I₁
  obtain ⟨pb,pu,rp,sp,hp,hr,op,os⟩ := clip_bounds hex
  have tp : (48:ℝ) ≤ t := by exact_mod_cast floor
  have pos : (0:ℝ) < t := by linarith
  have vp := spacing_pos hex
  have off : 0 ≤ rowOffset hex := by
    unfold rowOffset
    split <;> positivity
  have radiusL : (t:ℝ)*innerClip hex ≤ ((40*t+1:ℕ):ℝ)/2-padding hex := by
    unfold innerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr pb)]
  have radiusU : ((40*t+1:ℕ):ℝ)/2+padding hex < (t:ℝ)*outerClip hex := by
    unfold outerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (by linarith : 0 ≤ 51/100+padding hex)]
  have rowL : (t:ℝ)*innerHeight hex ≤ ((18*t:ℕ):ℝ)*latticeSpacing hex := by
    unfold innerHeight; push_cast; linarith only
  have rowU : ((18*t:ℕ):ℝ)*latticeSpacing hex+latticeSpacing hex/2+rowOffset hex ≤
      (t:ℝ)*outerHeight hex := by
    unfold outerHeight innerHeight
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp)
      (by linarith : 0 ≤ latticeSpacing hex/2+rowOffset hex)]
  have low := clipped_count_lower hex (18*t) (40*t+1) (mul_pos pos rp)
    (mul_nonneg pos.le hp) (mul_le_mul_of_nonneg_left hr pos.le) radiusL rowL
  have high := clipped_count_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  have energy := clipped_node_energy_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  rw [area_scale _ _ pos] at low high
  rw [moment_scale _ _ pos] at energy
  have indices : 2*(18*t)+1 = 36*t+1 := by omega
  rw [indices] at low high energy
  refine ⟨low,high,?_⟩
  apply le_trans _ energy
  apply mul_le_mul_of_nonneg_left _ vp.le
  apply le_add_of_nonneg_right
  positivity

theorem inner_area_positive (hex : Bool) : 0 < clipArea (innerClip hex) (innerHeight hex) := by
  obtain ⟨_,_,r,_,_,_,_,_⟩ := clip_bounds hex
  have h : 0 < innerHeight hex := mul_pos (by norm_num) (spacing_pos hex)
  have u := arcsin_pos.mpr (div_pos h r)
  have upper := arcsin_le_pi_div_two (innerHeight hex / innerClip hex)
  have s := sin_nonneg_of_mem_Icc (show 2*arcsin (innerHeight hex / innerClip hex) ∈
    Set.Icc 0 π from ⟨by linarith,by linarith⟩)
  exact mul_pos (sq_pos_of_pos r) (by linarith)

/-- The discrete mean squared radius in period units times t squared is
controlled by a single fixed continuous-moment ratio. -/
theorem scaled_mean_square (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu2 I (columnNode hex 1) ≤ (t:ℝ)^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  have area := inner_area_positive hex
  obtain ⟨lo,_,energy⟩ := scaled_geometry hex t floor
  have tp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have vp := spacing_pos hex
  have nc : (0:ℝ) < I.card := by
    change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
    have := (mul_pos (sq_pos_of_pos tp) area).trans_le lo
    exact (mul_pos_iff_of_pos_right vp).1 this
  have eqn (i : ℤ × ℤ) : ‖columnNode hex 1 i‖^2 ≥ 0 := sq_nonneg _
  have nn := Finset.sum_nonneg (s := I) (fun i _ => eqn i)
  unfold diskMu2
  apply (div_le_iff₀ nc).2
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ area]
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
  have scale := mul_le_mul_of_nonneg_left lo nn
  have outside := mul_le_mul_of_nonneg_right energy (Nat.cast_nonneg (α := ℝ) I.card)
  apply le_of_mul_le_mul_left (a := (t:ℝ)^2) _ (sq_pos_of_pos tp)
  nlinarith only [scale,outside]

/-- Bounds for precisely the two physical moments that occur in diskGain and diskCardX. -/
theorem physical_moments (hex : Bool) (t : ℕ) (floor : 48 ≤ t) {ω : ℝ} (hp : 0 ≤ ω) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu1 I (columnNode hex ω) ≤ (if hex then ω * sqrt 3 / 3 else 0) ∧
    diskMu2 I (columnNode hex ω) ≤ (ω*(t:ℝ))^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  refine ⟨disk_centroid_uniform hex hp _ _, ?_⟩
  have scaled := mul_le_mul_of_nonneg_left (scaled_mean_square hex t floor) (sq_nonneg ω)
  rw [column_second_moment] at scaled ⊢
  simpa only [one_pow, one_mul, mul_div_assoc, mul_pow, mul_assoc] using scaled

/-- All three neighbour budgets apply to every disk in the degree law. -/
theorem physical_neighbours (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let n := (diskColumns hex (36*t+1) (40*t+1)).card - 1
    let c := π/latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n ∧
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  intro n c
  have fits : (2*0+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by nlinarith
  have count := strip_disk_lower hex (18*t) 0 (40*t+1) fits
  simp only [Nat.mul_zero, zero_add, Nat.mul_one, ← Nat.mul_assoc] at count
  norm_num at count
  have enough : 400 ≤ n := by dsimp [n]; omega
  exact ⟨logarithmic_sum hex n enough, reciprocal_sums hex n⟩

end GammaMeasure.UniformLaw
