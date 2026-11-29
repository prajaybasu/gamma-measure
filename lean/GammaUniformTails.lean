module
public import GammaNeighborSums
public import GammaChartScalars

/-! Neighbour estimates which are uniform in the number of disk nodes. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset MeasureTheory Set
open scoped Interval

private theorem density_bounds (hex : Bool) : 3 < π/latticeSpacing hex ∧
    π/latticeSpacing hex < 4 := by
  have hp := spacing_pos hex
  have lo : (4/5:ℝ) ≤ latticeSpacing hex := by
    cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
    · norm_num
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [(spacing_bounds hex).2, Real.pi_gt_three]
  · rw [div_lt_iff₀ hp]; linarith [Real.pi_lt_d4]

private theorem shell_small (hex : Bool) : (shortLatticeVectors hex).card ≤ 400 := by
  let S := shortLatticeVectors hex
  have nz : (0 : ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pack := difference_count_radius hex S (R := 8) (by norm_num) nz (by
    intro i hi
    exact_mod_cast (by simpa using ((short_vector_complete hex _).1 hi).2 :
      latticeSquare hex i ≤ (8:ℤ)^2))
  have : (S.card:ℝ) ≤ 400 := by linarith [(density_bounds hex).2]
  exact_mod_cast this

private def cut (hex : Bool) (n : ℕ) := min n (shortLatticeVectors hex).card

private theorem sum_integral (mode : TailMoment) (hex : Bool) (n : ℕ) :
    certificateNeighborSum mode hex n =
    (∑ j : Fin (cut hex n), mode.weight (orderedRadius hex (shortLatticeVectors hex)
      ⟨j.val, j.isLt.trans_le (min_le_right ..)⟩)) +
    ∫ x in ((cut hex n : ℕ):ℝ)..(n:ℝ), mode.weight (tailRadius hex x) := by
  rw [clipped_tail_integral mode hex (by exact_mod_cast (min_le_left n _ :
    cut hex n ≤ n))]
  rfl

private theorem integral_cap {f : ℝ → ℝ} {a b B : ℝ} (h : a ≤ b) (cont : Continuous f)
    (bound : ∀ x, f x ≤ B) : (∫ x in a..b, f x) ≤ (b-a)*B := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) h (cont.intervalIntegrable a b)
    (intervalIntegrable_const (c := B)) (fun x _ => bound x)

theorem reciprocal_sums (hex : Bool) (n : ℕ) :
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
    certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  let S := shortLatticeVectors hex
  let k := cut hex n
  have kn : (k:ℝ) ≤ n := by exact_mod_cast (min_le_left .. : k ≤ n)
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
    (le_max_left ..)
  have eight (x : ℝ) : 8 ≤ tailRadius hex x := le_max_left ..
  have ct : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
  have prefix_bound (f : ℝ → ℝ) (bound : ∀ r ≥ 1, f r ≤ 1) :
      (∑ j : Fin k, f (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) ≤ k := by
    exact (sum_le_sum (fun j _ => bound _ (ordered_radius_one hex S nz _))).trans_eq (by simp)
  constructor
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r) (fun r h => (div_le_one (by linarith)).2 h)
    have b := integral_cap kn (continuous_const.div ct (fun x => (pos x).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (eight x))
    change _ + _ ≤ _
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r^2)
      (fun r h => (div_le_one (by positivity)).2 (by nlinarith))
    have b := integral_cap kn
      (continuous_const.div (ct.pow 2) (fun x => (sq_pos_of_pos (pos x)).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8^2)
        (pow_le_pow_left₀ (by norm_num) (eight x) 2))
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]


/-- Beyond the fixed prefix the logarithmic sum has the coefficient one half
in front of n log n. This is the coefficient needed to cancel the log-radius loss. -/
theorem logarithmic_sum (hex : Bool) (n : ℕ) (hn : 400 ≤ n) :
    let c := π / latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n := by
  intro c
  obtain ⟨cl,cu⟩ : 3 < c ∧ c < 4 := density_bounds hex
  have cp : 0 < c := by linarith
  let S := shortLatticeVectors hex
  let k := cut hex n
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nd : (400:ℝ) ≤ n := by exact_mod_cast hn
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pref : 0 ≤ ∑ j : Fin k, log (orderedRadius hex S ⟨j.val,
      j.isLt.trans_le (min_le_right ..)⟩) :=
    sum_nonneg (fun _ _ => log_nonneg (ordered_radius_one hex S nz _))
  let f (x : ℝ) := log (tailRadius hex x)
  let b (x : ℝ) := log (x/c)/2 + log (9/10)
  let B (x : ℝ) := x*(b x-1/2)
  have ct : Continuous f := by
    apply Continuous.log (by unfold tailRadius; fun_prop)
    exact fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) (le_max_left ..)).ne'
  have fpos (x : ℝ) : 0 ≤ f x := log_nonneg
    (le_trans (by norm_num : (1:ℝ) ≤ 8) (le_max_left ..))
  have span : 0 ≤ ∫ x in (k:ℝ)..400, f x :=
    intervalIntegral.integral_nonneg ks (fun x _ => fpos x)
  have dom (x : ℝ) (hx : 400 ≤ x) : b x ≤ f x := by
    have xpos : 0 < x/c := div_pos (by linarith) cp
    have nine : 9 ≤ sqrt (x/c) := le_sqrt_of_sq_le ((le_div_iff₀ cp).2 (by linarith))
    have inc : sqrt (x/c) ≤ sqrt ((x+1)/c) := by gcongr; linarith
    have radius : (9/10)*sqrt (x/c) ≤ tailRadius hex x :=
      (by linarith : (9/10)*sqrt (x/c) ≤ sqrt ((x+1)/c) - 9/10).trans (le_max_right ..)
    have cmp := log_le_log (mul_pos (by norm_num) (sqrt_pos.mpr xpos)) radius
    rw [log_mul (by norm_num) (sqrt_pos.mpr xpos).ne',log_sqrt xpos.le] at cmp
    dsimp [b,f]; linarith
  have bcont : ContinuousOn b (uIcc 400 (n:ℝ)) := by
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.div_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have := (uIcc_of_le nd ▸ hx).1
    exact (div_pos (by linarith) cp).ne'
  have deriv (x : ℝ) (hx : x ∈ uIcc 400 (n:ℝ)) : HasDerivAt B (b x) x := by
    have := (uIcc_of_le nd ▸ hx).1
    have xp : 0 < x := by linarith
    have der := (((((hasDerivAt_id x).div_const c).log (div_pos xp cp).ne').div_const 2
      ).add_const (log (9/10))).sub_const (1/2)
    convert (hasDerivAt_id x).mul der using 1
    · rfl
    change b x = 1*(b x-1/2) + x*((1/c/(x/c))/2)
    field_simp
    ring
  have integral := intervalIntegral.integral_mono_on (μ := volume) nd bcont.intervalIntegrable
    (ct.intervalIntegrable _ _) (fun x hx => dom x hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv bcont.intervalIntegrable] at integral
  have upper : log (400/c) ≤ 8 * log 2 := by
    rw [show (8:ℝ) * log 2 = log (2^8) by rw [log_pow]; norm_num]
    apply log_le_log (div_pos (by norm_num) cp)
    apply (div_le_iff₀ cp).2
    linarith
  have fixed : B 400 ≤ 900 := by
    dsimp [B,b]
    linarith [Real.log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/10)]
  rw [sum_integral]
  change _ ≤ _ + ∫ x in (k:ℝ)..n, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable (k:ℝ) 400)
    (ct.intervalIntegrable 400 n)]
  change _ ≤ (∑ j : Fin k, log (orderedRadius hex S _)) + _
  dsimp only [B,b] at integral
  dsimp only [B,b] at fixed
  linarith

end GammaMeasure.UniformLaw
