module
public import GammaDiskOrder

/-! The three radial antiderivatives in the numerical disk certificate. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real Set
open scoped Interval

inductive TailMoment | logarithm | reciprocal | reciprocalSquare

def TailMoment.weight (mode : TailMoment) (u : ℝ) : ℝ := match mode with
  | .logarithm => log u
  | .reciprocal => 1/u
  | .reciprocalSquare => 1/u^2

def TailMoment.primitive (mode : TailMoment) (c u : ℝ) : ℝ := match mode with
  | .logarithm => u^2*(log u/2-1/4)+c*u*(log u-1)
  | .reciprocal => u+c*log u
  | .reciprocalSquare => log u-c/u

theorem weighted_primitive (mode : TailMoment) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    HasDerivAt (mode.primitive c) ((u+c)*mode.weight u) u := by
  have x := hasDerivAt_id u
  have logx := Real.hasDerivAt_log hu.ne'
  have con (z : ℝ) := hasDerivAt_const u z
  cases mode
  · convert ((x.pow 2).mul ((logx.div_const 2).sub (con (1/4)))).add
      (((con c).mul x).mul (logx.sub (con 1))) using 1
    · rfl
    change (u+c)*log u = _
    dsimp
    field_simp
    ring
  · convert x.add ((con c).mul logx) using 1
    · rfl
    change (u+c)*(1/u) = _
    field_simp
    ring
  · convert logx.sub ((con c).div x hu.ne') using 1
    · rfl
    change (u+c)*(1/u^2) = _
    dsimp
    field_simp
    ring

def inverseRadius (A c x : ℝ) : ℝ := sqrt ((x+1)/A) - c

theorem inverse_radius_deriv {A x : ℝ} (hA : 0 < A) (hx : 0 < x + 1) (c : ℝ) :
    HasDerivAt (inverseRadius A c) ((2*A*(inverseRadius A c x+c))⁻¹) x := by
  have pos := div_pos hx hA
  convert ((((hasDerivAt_id x).add_const 1).div_const A).sqrt pos.ne').sub_const c using 1
  · rfl
  simp only [mul_comm, inverseRadius, div_eq_mul_inv, sub_add_cancel, mul_inv_rev, mul_one,
      id_eq]
  exact mul_assoc ..

theorem radial_integral (mode : TailMoment) {A c a b : ℝ} (hA : 0 < A) (hc : 0 ≤ c)
    (hab : a ≤ b) (ha : 0 < inverseRadius A c a) :
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (u x)) = 2*A*(mode.primitive c (u b)-mode.primitive c (u a)) := by
  intro u
  have mono : Monotone u := by
    intro x y h
    dsimp [u,inverseRadius]; gcongr
  have positive (x : ℝ) (hx : x ∈ uIcc a b) : 0<u x := ha.trans_le (mono ((uIcc_of_le hab ▸ hx).1))
  have der (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => 2*A*mode.primitive c (u y)) (mode.weight (u x)) x := by
    have hux := positive x hx
    have pos : 0<x+1 := by
      have hs : 0 < sqrt ((x+1)/A) := by change 0 < sqrt ((x+1)/A)-c at hux; linarith
      exact (div_pos_iff_of_pos_right hA).mp (Real.sqrt_pos.mp hs)
    have nonzero : u x+c ≠ 0 := by linarith
    convert (((weighted_primitive mode hux c).comp x (inverse_radius_deriv hA pos c)).const_mul
        (2*A)) using 1
    · rfl
    change _ = 2*A*((u x+c)*mode.weight (u x)*(2*A*(u x+c))⁻¹)
    field_simp
  have continuity : ContinuousOn (fun x => mode.weight (u x)) (uIcc a b) := by
    have cu : Continuous u := by change Continuous (fun x : ℝ => sqrt ((x+1)/A)-c); fun_prop
    cases mode
    · exact cu.continuousOn.log (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div cu.continuousOn (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div (cu.pow 2).continuousOn (fun x hx =>
      pow_ne_zero _ (positive x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der continuity.intervalIntegrable]
  ring

/-- The clipped midpoint is computed on real numbers before enclosing it
with intervals. The tail integral is used only when it runs forwards. -/
theorem clipped_tail_integral (mode : TailMoment) (hex : Bool) {a b : ℝ} (hab : a ≤ b) :
    let A := π/latticeSpacing hex
    let c : ℝ := 9/10
    let mid := min (max (A*(8+c)^2-1) a) b
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (tailRadius hex x)) =
      (mid-a)*mode.weight 8 +
        if mid=b then 0 else 2*A*(mode.primitive c (u b)-mode.primitive c (u mid)) := by
  intro A c mid u
  have ha : 0<A := div_pos Real.pi_pos (spacing_pos hex)
  have hc : 0≤c := by norm_num [c]
  let cross := A*(8+c)^2-1
  have lo : a ≤ mid := le_min (le_max_right _ _) hab
  have hi : mid≤b := min_le_right _ _
  have base (x : ℝ) (hx : x≤cross) : tailRadius hex x = 8 := by
    apply max_eq_left
    apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ ha).mpr ?_⟩
    change x≤A*(8+c)^2-1 at hx
    change x+1≤(8+c)^2*A
    linarith
  have high (x : ℝ) (hx : cross≤x) : 8≤u x := by
    apply le_sub_iff_add_le.mpr
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ ha).mpr
    change A*(8+c)^2-1≤x at hx
    linarith
  have continuousW : ContinuousOn (fun x => mode.weight (tailRadius hex x)) Set.univ := by
    have h : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
    have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
        (le_max_left _ _)
    cases mode
    · exact h.continuousOn.log (fun x _ => (pos x).ne')
    · exact continuousOn_const.div h.continuousOn (fun x _ => (pos x).ne')
    · exact continuousOn_const.div (h.pow 2).continuousOn (fun x _ => pow_ne_zero _ (pos x).ne')
  have continuousF := continuousOn_univ.mp continuousW
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuousF.intervalIntegrable a mid)
    (continuousF.intervalIntegrable mid b)]
  congr 1
  · by_cases e : a=mid
    · rw [←e]; simp
    · have xle : mid ≤ cross := by
        apply (min_le_left ..).trans
        apply max_le le_rfl
        by_contra! hx
        exact e (by change a=min (max cross a) b; rw [max_eq_right hx.le,min_eq_left hab])
      rw [intervalIntegral.integral_congr (g := fun _ => mode.weight 8)
        (fun x hx => by rw [base x (((Set.uIcc_of_le lo ▸ hx).2).trans xle)])]
      simp
  · split
    · next e => rw [e]; simp
    · next e =>
        have eqn : mid = max cross a := min_eq_left (by
          by_contra! gt
          exact e (min_eq_right gt.le))
        have hmid : cross ≤ mid := eqn ▸ le_max_left _ _
        rw [intervalIntegral.integral_congr (g := fun x => mode.weight (u x)) (fun x hx => by
          change mode.weight (max 8 (u x)) = _
          rw [max_eq_right (high x (hmid.trans ((Set.uIcc_of_le hi ▸ hx).1)))])]
        exact radial_integral mode ha hc hi (lt_of_lt_of_le (by norm_num) (high mid hmid))
end GammaMeasure
