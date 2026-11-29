module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Sqrt

/-! Rational enclosures for the fixed constants in the uniform disk law.
A domain or rounding check which fails invalidates its whole expression. -/
@[expose] public noncomputable section
namespace GammaMeasure.Scalar
open Real

structure Value where
  val : ℝ
  lo : ℚ
  hi : ℚ
  ok : Bool
  sound : ok = true → (lo : ℝ) ≤ val ∧ val ≤ hi

def rat (q : ℚ) : Value := ⟨q,q,q,true,fun _ => ⟨le_rfl,le_rfl⟩⟩

def plus (a b : Value) : Value :=
  ⟨a.val+b.val,a.lo+b.lo,a.hi+b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨add_le_add (a.sound ha).1 (b.sound hb).1,add_le_add (a.sound ha).2 (b.sound hb).2⟩⟩

def minus (a b : Value) : Value :=
  ⟨a.val-b.val,a.lo-b.hi,a.hi-b.lo,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨sub_le_sub (a.sound ha).1 (b.sound hb).2,sub_le_sub (a.sound ha).2 (b.sound hb).1⟩⟩

def times (a b : Value) : Value :=
  ⟨a.val*b.val,
    min (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*min 0 b.lo,
    max (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*max 0 b.hi, a.ok && b.ok, by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨al,au⟩ := a.sound ha
    obtain ⟨bl,bu⟩ := b.sound hb
    push_cast
    have pre : min ((a.lo:ℝ)*b.lo) (a.lo*b.hi) ≤ a.lo*b.val ∧
        (a.lo:ℝ)*b.val ≤ max ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi) := by
      by_cases s : 0 ≤ (a.lo:ℝ)
      · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left bl s),
          (mul_le_mul_of_nonneg_left bu s).trans (le_max_right ..)⟩
      · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left bu (le_of_not_ge s)),
          (mul_le_mul_of_nonpos_left bl (le_of_not_ge s)).trans (le_max_left ..)⟩
    have low := mul_le_mul_of_nonneg_left ((min_le_right 0 (b.lo:ℝ)).trans bl) (sub_nonneg.mpr al)
    have high := mul_le_mul_of_nonneg_left (bu.trans (le_max_right 0 (b.hi:ℝ))) (sub_nonneg.mpr al)
    constructor
    · nlinarith only [pre.1,low,mul_le_mul_of_nonpos_right (sub_le_sub_right au (a.lo:ℝ))
        (min_le_left 0 (b.lo:ℝ))]
    · nlinarith only [pre.2,high,mul_le_mul_of_nonneg_right (sub_le_sub_right au (a.lo:ℝ))
        (le_max_left 0 (b.hi:ℝ))]⟩

def inv (a : Value) : Value :=
  ⟨a.val⁻¹,a.hi⁻¹,a.lo⁻¹,a.ok && decide (0 < a.lo),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have p : (0:ℝ) < a.lo := by exact_mod_cast of_decide_eq_true pos
    have ⟨l,u⟩ := a.sound ok
    push_cast
    exact ⟨inv_anti₀ (p.trans_le l) u,inv_anti₀ p l⟩⟩

def divide (a b : Value) := times a (inv b)

def maximum (a b : Value) : Value :=
  ⟨max a.val b.val,max a.lo b.lo,max a.hi b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨max_le_max (a.sound ha).1 (b.sound hb).1,max_le_max (a.sound ha).2 (b.sound hb).2⟩⟩

/-- Shorten the rational endpoints. The original endpoints must be contained. -/
def enclose (a : Value) (lo hi : ℚ) : Value :=
  ⟨a.val,lo,hi,a.ok && decide (lo ≤ a.lo ∧ a.hi ≤ hi),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    have ⟨l,u⟩ := of_decide_eq_true cmp
    exact ⟨(by exact_mod_cast l : (lo:ℝ) ≤ a.lo).trans (a.sound ok).1,
      (a.sound ok).2.trans (by exact_mod_cast u)⟩⟩

def precision : ℕ := 10^12

def rounded (a : Value) : Value :=
  enclose a (⌊a.lo*precision⌋ / (precision:ℚ)) (⌈a.hi*precision⌉ / (precision:ℚ))

/-- The squared endpoints are checked over the rationals before accepting a square root. -/
def root (a : Value) : Value :=
  let floorRoot (q : ℚ) := (⌊q*precision^2⌋₊.sqrt : ℚ) / precision
  let l := floorRoot a.lo
  let u := floorRoot a.hi + 1/precision
  ⟨sqrt a.val,l,u,a.ok && decide (0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ a.lo ∧ a.hi ≤ u^2),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,up,low,high⟩ := of_decide_eq_true cmp
    have ⟨al,au⟩ := a.sound ok
    have ls : (l:ℝ)^2 ≤ a.lo := by exact_mod_cast low
    refine ⟨le_sqrt_of_sq_le (ls.trans al),(sqrt_le_iff).2 ⟨by exact_mod_cast up,?_⟩⟩
    exact au.trans (by exact_mod_cast high)⟩

def piBox : Value := ⟨π,3.141592653589793,3.141592653589794,true,by
  intro _
  norm_num
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]⟩

def logTwo : Value := ⟨log 2,0.6931471803,0.6931471808,true,by
  intro _
  norm_num
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]⟩


instance : Add Value := ⟨plus⟩
instance : Sub Value := ⟨minus⟩
instance : Mul Value := ⟨times⟩
instance : Div Value := ⟨divide⟩
instance (n : ℕ) : OfNat Value n := ⟨rat n⟩

def powN (a : Value) : ℕ → Value
  | 0 => rat 1
  | n + 1 => powN a n * a

instance : HPow Value ℕ Value := ⟨powN⟩

@[simp] theorem rat_val (q : ℚ) : (rat q).val = q := rfl
@[simp] theorem val_num (n : ℕ) : (ofNat(n) : Value).val = n := by
  change ((n:ℚ):ℝ) = n
  norm_cast
@[simp] theorem val_add (a b : Value) : (a+b).val = a.val+b.val := rfl
@[simp] theorem val_sub (a b : Value) : (a-b).val = a.val-b.val := rfl
@[simp] theorem val_mul (a b : Value) : (a*b).val = a.val*b.val := rfl
@[simp] theorem val_div (a b : Value) : (a/b).val = a.val/b.val := by
  change a.val * b.val⁻¹ = _
  rw [div_eq_mul_inv]
@[simp] theorem val_pow (a : Value) (n : ℕ) : (a^n).val = a.val^n := by
  induction n with
  | zero => change ((1:ℚ):ℝ) = _; simp
  | succ n ih => exact (congrArg (· * a.val) ih).trans (pow_succ _ _).symm
@[simp] theorem val_rounded (a : Value) : (rounded a).val = a.val := rfl

def logSeries (z : ℚ) := ∑ i ∈ Finset.range 12, z^(2*i+1) / (2*(i:ℚ)+1)

/-- Positive mantissas are handled by the convergent odd logarithm series. -/
def logMantissa (y : ℚ) : Value :=
  let z := (y-1)/(y+1)
  let s := logSeries z
  ⟨log y,2*s,2*(s+z^25/(1-z^2)),decide (0 ≤ z ∧ z < 1 ∧ (1+z)/(1-z) = y),by
    intro h
    obtain ⟨p,u,eq⟩ := of_decide_eq_true h
    have p' : (0:ℝ) ≤ z := by exact_mod_cast p
    have u' : (z:ℝ) < 1 := by exact_mod_cast u
    have eq' : (1+(z:ℝ))/(1-z) = y := by exact_mod_cast eq
    have l := sum_range_le_log_div p' u' 12
    have r := log_div_le_sum_range_add p' u' 12
    rw [eq'] at l r
    dsimp only [s,logSeries]
    push_cast
    norm_num1 at r
    constructor <;> linarith⟩

def logRat (q : ℚ) : Value :=
  let k₀ : ℤ := (q.num.natAbs.log2:ℤ) - q.den.log2
  let k := if q < (2:ℚ)^k₀ then k₀-1 else k₀
  let y := q/(2:ℚ)^k
  let v := plus (times (rat k) logTwo) (logMantissa y)
  ⟨log q,v.lo,v.hi,v.ok && decide (0 < q),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have qp : (0:ℝ) < q := by exact_mod_cast of_decide_eq_true pos
    have hval : v.val = log q := by
      change ((k:ℚ):ℝ)*log 2 + log (y:ℝ) = _
      dsimp only [y]
      push_cast
      rw [Real.log_div qp.ne' (by positivity), Real.log_zpow]
      ring
    exact hval ▸ v.sound ok⟩

def logarithm (a : Value) : Value :=
  let l := logRat a.lo
  let u := logRat a.hi
  rounded ⟨log a.val,l.lo,u.hi,(a.ok && l.ok && u.ok) && decide (0 < a.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨av,lv⟩,uv⟩,p⟩ := h
    have p' : (0:ℝ) < a.lo := by exact_mod_cast p
    have ⟨al,au⟩ := a.sound av
    exact ⟨(l.sound lv).1.trans (log_le_log p' al),
      (log_le_log (p'.trans_le al) au).trans (u.sound uv).2⟩⟩

/-- Third-order Taylor enclosure on a small symmetric interval. -/
def sinSmall (x : Value) : Value :=
  let p := x - (x^(3:ℕ))/6
  let m := max |x.lo| |x.hi|
  let e := m^5/100
  ⟨sin x.val,p.lo-e,p.hi+e,(x.ok && p.ok) && decide (m ≤ 1),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨hx,hp⟩,hm⟩ := h
    have mm : |x.val| ≤ (m:ℝ) := by
      dsimp only [m]
      push_cast
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans (x.sound hx).1)
      · exact (x.sound hx).2.trans ((le_abs_self _).trans (le_max_right ..))
    have ht := abs_le.mp (sin_bound (mm.trans (by exact_mod_cast hm)))
    have bd := pow_le_pow_left₀ (abs_nonneg _) mm 5
    have ⟨l,u⟩ := p.sound hp
    simp only [p,val_sub,val_div,val_pow,val_num] at l u
    dsimp only [e]
    push_cast
    constructor <;> linarith⟩

def triple (a : Value) := rounded (3*a - 4*(a^(3:ℕ)))

/-- Triple-angle range reduction before evaluation of the Taylor remainder. -/
def sine (x : Value) : Value :=
  let y := x / 243
  let s := triple (triple (triple (triple (triple (rounded (sinSmall y))))))
  ⟨sin x.val,s.lo,s.hi,s.ok,by
    intro ok
    have tri (a : Value) : (triple a).val = 3*a.val-4*a.val^3 := by
      norm_num [triple,val_rounded,val_sub,val_mul,val_num,val_pow]
    have hs : s.val = sin x.val := by
      dsimp only [s]
      repeat rw [tri]
      rw [show (rounded (sinSmall y)).val = sin (x.val / 243) by change sin (x / 243).val = _; simp]
      repeat rw [← sin_three_mul]
      congr 1
      ring
    exact hs ▸ s.sound ok⟩

/-- Rational angle witnesses are verified by sine comparisons on its monotonicity interval. -/
def arcsine (x : Value) (l u : ℚ) : Value :=
  let sl := sine (rat l)
  let su := sine (rat u)
  ⟨arcsin x.val,l,u,(x.ok && sl.ok && su.ok) && decide
    (0 ≤ l ∧ l ≤ 3/2 ∧ 0 ≤ u ∧ u ≤ 3/2 ∧ -1 ≤ x.lo ∧ x.hi ≤ 1 ∧
       sl.hi ≤ x.lo ∧ x.hi ≤ su.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hx,hl⟩,hu⟩,lp,lu,up,uu,xl,xu,slx,xsu⟩ := h
    have ang (q : ℚ) (p : 0 ≤ q) (b : q ≤ 3/2) :
        (q:ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by
      have p' : (0:ℝ) ≤ q := by exact_mod_cast p
      have b' : (q:ℝ) ≤ 3/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr b
      constructor <;> linarith [pi_gt_three]
    have ⟨lo,hi⟩ := x.sound hx
    have ran : x.val ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨(by exact_mod_cast xl : (-1:ℝ) ≤ x.lo).trans lo, hi.trans (by exact_mod_cast xu)⟩
    exact ⟨(le_arcsin_iff_sin_le (ang _ lp lu) ran).2
        ((sl.sound hl).2.trans ((by exact_mod_cast slx : (sl.hi:ℝ) ≤ x.lo).trans lo)),
      (arcsin_le_iff_le_sin ran (ang _ up uu)).2
        (hi.trans ((by exact_mod_cast xsu : (x.hi:ℝ) ≤ su.lo).trans (su.sound hu).1))⟩⟩

end GammaMeasure.Scalar
