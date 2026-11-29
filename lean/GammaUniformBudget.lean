module
public import GammaUniformSlacks
public import GammaUniformLaw
import all GammaDiskShape

/-! Dimensionless bounds for the actual, degree-dependent disks.
The clipped-area and moment estimates give intervals for the normalized node data.
Interval endpoints are independent of the degree. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset Scalar

def rangeValue (v : ℝ) (l u : ℚ) : Value :=
  ⟨max l (min u v),l,u,decide (l ≤ u),by
    intro h
    exact ⟨le_max_left ..,max_le (by exact_mod_cast of_decide_eq_true h) (min_le_left ..)⟩⟩

theorem rangeValue_val {v : ℝ} {l u : ℚ} (h : (l : ℝ) ≤ v ∧ v ≤ u) :
    (rangeValue v l u).val = v := by
  change max _ (min _ _) = _
  rw [min_eq_right h.2,max_eq_right h.1]

structure NormalizedInput where
  scale : ℝ
  dimension : ℝ
  count : ℝ
  centroid : ℝ
  moment : ℝ
  period : ℝ
  deriving Inhabited

def countLo (hex : Bool) : ℚ := if hex then 1276.40 else 1209.26
def countHi (hex : Bool) : ℚ := if hex then 1279.58 else 1212.30
def rmsHi (hex : Bool) : ℚ := if hex then 13.505 else 13.941
def centroidHi (hex : Bool) : ℚ := if hex then 0.01203 else 0
def maxScale (hex : Bool) : ℚ := if hex then 212133 else 264576

structure NormalizedInput.Valid (hex : Bool) (i : NormalizedInput) : Prop where
  t : 48 ≤ i.scale ∧ i.scale ≤ maxScale hex
  d : 0 ≤ i.dimension ∧ i.dimension ≤ 1
  n : (countLo hex:ℝ) ≤ i.count ∧ i.count ≤ countHi hex
  m₁ : 0 ≤ i.centroid ∧ i.centroid ≤ centroidHi hex
  m₂ : 0 ≤ i.moment ∧ i.moment ≤ ((rmsHi hex)^2:ℚ)
  ω : 2 ≤ i.period ∧ i.period ≤ 6

/-- The two count bounds and the RMS bound used for arbitrary degrees. -/
theorem geometry_ranges (hex : Bool) :
    (countLo hex:ℝ) ≤ (geometry hex).1.val ∧
    (geometry hex).2.1.val ≤ countHi hex ∧ (geometry hex).2.2.val ≤ rmsHi hex := by
  have check : (geometry hex).1.ok && (geometry hex).2.1.ok && (geometry hex).2.2.ok &&
      decide (countLo hex ≤ (geometry hex).1.lo ∧ (geometry hex).2.1.hi ≤ countHi hex ∧
        (geometry hex).2.2.hi ≤ rmsHi hex) := by
    cases hex <;> decide +kernel
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨v,w⟩,z⟩,lo,hi,rms⟩ := check
  exact ⟨(by exact_mod_cast lo : (countLo hex:ℝ) ≤ (geometry hex).1.lo).trans
      (((geometry hex).1.sound v).1),
    (((geometry hex).2.1.sound w).2).trans (by exact_mod_cast hi),
    (((geometry hex).2.2.sound z).2).trans (by exact_mod_cast rms)⟩

def physicalInput (hex : Bool) (d : ℕ) : NormalizedInput :=
  let t : ℝ := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  ⟨t,d/t^2,I.card/t^2, diskMu1 I (DiskCell.node hex)/(ω*t),
    diskMu2 I (DiskCell.node hex)/(ω*t)^2,ω⟩

theorem physical_valid {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (physicalInput hex d).Valid hex := by
  let t := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  obtain ⟨floor,upper,dim,_⟩ := scale_bounds d (degreeCap hex) hd cap
  have floor' : (48:ℝ) ≤ t := by exact_mod_cast floor
  have tp : 0 < (t:ℝ) := by linarith
  have tp2 := sq_pos_of_pos tp
  have tmax : (scale (degreeCap hex):ℝ) ≤ maxScale hex := by
    have hs : scale (degreeCap hex) ≤ (if hex then 212133 else 264576) := by
      cases hex <;> decide +kernel
    cases hex <;> norm_num [maxScale] at hs ⊢ <;> exact_mod_cast hs
  have vp := spacing_pos hex
  have ⟨op,ou⟩ := chart_period_bounds hex
  have op' : 0 < ω := by dsimp [ω]; linarith
  have top : ω ≤ 6 := by
    have := (div_lt_iff₀ pi_pos).mp ou
    dsimp [ω]
    linarith [pi_lt_four]
  have ⟨nl,nu,_⟩ := scaled_geometry hex t floor
  have ⟨ml,mu⟩ := physical_moments hex t floor op'.le
  have ⟨gl,gu,gr⟩ := geometry_ranges hex
  obtain ⟨cl,cu,cr⟩ := geometry_spec hex
  rw [cl] at gl
  rw [cu] at gu
  rw [cr] at gr
  have countL := (le_div_iff₀ vp).mp gl
  have countU := (div_le_iff₀ vp).mp gu
  have lb := mul_le_mul_of_nonneg_left countL tp2.le
  have ub := mul_le_mul_of_nonneg_left countU tp2.le
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at nl
  change (I.card:ℝ)*_ ≤ (t:ℝ)^2*_ at nu
  have den := mul_pos op' tp
  have rmsB := (sqrt_le_iff).mp gr
  constructor
  · exact ⟨floor',(by exact_mod_cast upper : (t:ℝ) ≤ scale (degreeCap hex)).trans tmax⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) tp2.le,(div_le_one tp2).mpr (by exact_mod_cast dim)⟩
  · change (countLo hex:ℝ) ≤ (I.card:ℝ)/(t:ℝ)^2 ∧ (I.card:ℝ)/(t:ℝ)^2 ≤ (countHi hex:ℝ)
    rw [le_div_iff₀ tp2,div_le_iff₀ tp2]
    constructor
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [lb,nl]
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [ub,nu]
  · change 0 ≤ diskMu1 I _ / _ ∧ _ ≤ _
    constructor
    · exact div_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) den.le
    · apply (div_le_iff₀ den).mpr
      apply ml.trans
      cases hex
      · norm_num [centroidHi]
      · have sq := sq_sqrt (by positivity : 0 ≤ (3:ℝ))
        have lim : sqrt 3 ≤ 1.7321 := by nlinarith [sqrt_nonneg 3]
        norm_num [centroidHi]
        nlinarith only [op',mul_le_mul_of_nonneg_left lim op'.le,
          mul_le_mul_of_nonneg_left floor' op'.le]
  · constructor
    · exact div_nonneg (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
        (sq_nonneg _)
    · change diskMu2 I _ / (ω*(t:ℝ))^2 ≤ _
      push_cast
      change diskMu2 I (DiskCell.node hex) ≤ (ω*(t:ℝ))^2 * _ at mu
      rw [mul_comm ((ω*(t:ℝ))^2)] at mu
      exact ((div_le_iff₀ (sq_pos_of_pos den)).mpr mu).trans rmsB.2
  · exact ⟨op,top⟩

/-- Agreement of the three computational fields; the enclosed real may differ. -/
def SameBox (a b : Value) : Prop := a.lo=b.lo ∧ a.hi=b.hi ∧ a.ok=b.ok

structure BoxFamily where
  atInput : NormalizedInput → Value
  independent : ∀ i j, SameBox (atInput i) (atInput j)

namespace BoxFamily
def constant (v : Value) : BoxFamily := ⟨fun _ => v, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
def coord (f : NormalizedInput → ℝ) (l u : ℚ) : BoxFamily :=
  ⟨fun i => rangeValue (f i) l u,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

def unary (f : Value → Value)
    (hf : ∀ a b, SameBox a b → SameBox (f a) (f b)) (a : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i), fun i j => hf _ _ (a.independent i j)⟩

def binary (f : Value → Value → Value)
    (hf : ∀ a b c d, SameBox a c → SameBox b d → SameBox (f a b) (f c d))
    (a b : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i) (b.atInput i),
    fun i j => hf _ _ _ _ (a.independent i j) (b.independent i j)⟩

local macro "binary_congr" : tactic => `(tactic|
  (intro a b c d ha hb
   cases a with | mk av al au ak asound =>
    cases b with | mk bv bl bu bk bsound =>
     cases c with | mk cv cl cu ck csound =>
      cases d with | mk dv dl du dk dsound =>
       change al=cl ∧ au=cu ∧ ak=ck at ha
       change bl=dl ∧ bu=du ∧ bk=dk at hb
       obtain ⟨h₁,h₂,h₃⟩ := ha
       obtain ⟨h₄,h₅,h₆⟩ := hb
       subst cl; subst cu; subst ck; subst dl; subst du; subst dk
       exact ⟨rfl,rfl,rfl⟩))

local macro "unary_congr" : tactic => `(tactic|
  (intro a b h
   cases a with | mk av al au ak asound =>
    cases b with | mk bv bl bu bk bsound =>
     change al=bl ∧ au=bu ∧ ak=bk at h
     obtain ⟨h₁,h₂,h₃⟩ := h
     subst bl; subst bu; subst bk
     exact ⟨rfl,rfl,rfl⟩))

def add := binary plus (by binary_congr)
def sub := binary minus (by binary_congr)
def mul := binary times (by binary_congr)
def div := binary divide (by binary_congr)
def max := binary maximum (by binary_congr)
def sqrt := unary root (by unary_congr)
def log := unary logarithm (by unary_congr)

instance : Add BoxFamily := ⟨add⟩
instance : Sub BoxFamily := ⟨sub⟩
instance : Mul BoxFamily := ⟨mul⟩
instance : Div BoxFamily := ⟨div⟩
instance (n : ℕ) : OfNat BoxFamily n := ⟨constant (rat n)⟩
def pow (a : BoxFamily) (n : ℕ) : BoxFamily := unary (fun v => v^n) (by
  intro u v h
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have f : ∀ a b c d, SameBox a c → SameBox b d → SameBox (times a b) (times c d) := by
      binary_congr
    exact f _ _ _ _ ih h) a
instance : HPow BoxFamily ℕ BoxFamily := ⟨pow⟩

@[simp] theorem at_plus (a b : BoxFamily) (i) : (a+b).atInput i = a.atInput i + b.atInput i := rfl
@[simp] theorem at_minus (a b : BoxFamily) (i) : (a-b).atInput i = a.atInput i - b.atInput i := rfl
@[simp] theorem at_times (a b : BoxFamily) (i) : (a*b).atInput i = a.atInput i * b.atInput i := rfl
@[simp] theorem at_divide (a b : BoxFamily) (i) : (a/b).atInput i = a.atInput i / b.atInput i := rfl

@[simp] theorem at_num (n : ℕ) (i) : (ofNat(n) : BoxFamily).atInput i = ofNat(n) := rfl
@[simp] theorem at_pow (a : BoxFamily) (n : ℕ) (i) :
    (a^n).atInput i = (a.atInput i)^n := rfl
@[simp] theorem at_sqrt (a : BoxFamily) (i) : a.sqrt.atInput i = root (a.atInput i) := rfl
@[simp] theorem at_log (a : BoxFamily) (i) : a.log.atInput i = logarithm (a.atInput i) := rfl
@[simp] theorem at_max (a b : BoxFamily) (i) :
    (max a b).atInput i = maximum (a.atInput i) (b.atInput i) := rfl
@[simp] theorem at_constant (a : Value) (i) : (constant a).atInput i = a := rfl
@[simp] theorem at_coord (f : NormalizedInput → ℝ) (l u : ℚ) (i) :
    (coord f l u).atInput i = rangeValue (f i) l u := rfl
end BoxFamily

/-- Direct interval evaluation of the normalized degree-dependent quantities.
The logarithmic neighbour sum is combined with the cardinal logarithm before evaluation. -/
def budgetProgram (hex : Bool) : BoxFamily × BoxFamily :=
  let t := BoxFamily.coord NormalizedInput.scale 48 (maxScale hex)
  let d := BoxFamily.coord NormalizedInput.dimension 0 1
  let N := BoxFamily.coord NormalizedInput.count (countLo hex) (countHi hex)
  let m₁ := BoxFamily.coord NormalizedInput.centroid 0 (centroidHi hex)
  let m₂ := BoxFamily.coord NormalizedInput.moment 0 ((rmsHi hex)^2)
  let ω := BoxFamily.coord NormalizedInput.period 2 6
  let e := 1/t
  let e2 := e^(2:ℕ)
  let x := 8000000*t
  let bs := 54*(36+e)
  let b := bs*t
  let K := (36+e)*t+4
  let A := (9/5)/(54+1/((36+e)*t))+1/x
  let Z := 4*A*54+3*54/x+1/x
  let lx := if hex then 0 else BoxFamily.log (5/4)
  let ρ := BoxFamily.log 4+A*lx+bs*BoxFamily.log (4*K)/8000000
  let col := A*lx+bs/8+bs*BoxFamily.log (3*K)/8000000
  let ell := BoxFamily.log 4+BoxFamily.constant (rat (103883/100000))*(1+BoxFamily.log b)
  let q : BoxFamily := 5/4
  let cost := d*((1+q)*col+(Z+q)*ell)+q*ρ*e2+
    (1+q)*(d+e2)*BoxFamily.log ((A*x+1)*(b+1))/(2*x) + BoxFamily.log 3*e2/x
  let rad := 20+e/2
  let r := 20+3*e/2
  let out := 4*r
  let v := BoxFamily.constant (spacing hex)
  let σ (w : BoxFamily) := BoxFamily.log 8*e2+(BoxFamily.constant piBox)*(w+e/ω)^(2:ℕ)/(2*v)
  let cf := 2*A+bs/8000000
  let growth := cf*σ out+A*BoxFamily.log 3*e2+bs/8000000*BoxFamily.log (1+2*ω*t*out)*e2
  let common := cf*σ r+A*lx*e2+(BoxFamily.log (8/7)+BoxFamily.log b)*e2/x+
    bs*BoxFamily.log (4*K)/8000000*e2
  let V (w : BoxFamily) := w^(2:ℕ)+m₂+2*w*m₁
  let vs := 1/(16*r)
  let gain := N*(BoxFamily.log (out/BoxFamily.sqrt (V r))-vs*m₁-vs^(2:ℕ)*m₂/(2*(1-vs*rad)))
  let n := N-e2
  let c := (BoxFamily.constant piBox)/v
  let X (w : BoxFamily) := n*(BoxFamily.log ((1+e2/n)*c*V w/n)/2+1/2-BoxFamily.log (9/10))+
    e2*(900+BoxFamily.log (ω*(w+rad)*t))
  let hermite := BoxFamily.max (X r) (X out-gain)+(n/8+400*e2)/2+(n/64+400*e2)/4+
    BoxFamily.log (2*N*t^(2:ℕ)*x*x)*e2/x
  let err := BoxFamily.max (hermite+BoxFamily.log 64*e2) (Z*BoxFamily.log 64*e2)+common
  (gain-cost-growth, (if hex then 16100 else 15200)-(8+e/1000000)*(cost+err))

def normalizedMargins (hex : Bool) (i : NormalizedInput) : Value × Value :=
  ((budgetProgram hex).1.atInput i,(budgetProgram hex).2.atInput i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
-- The bounds are rational constants after projection, even for an unspecified input.
theorem normalized_positive (hex : Bool) (i : NormalizedInput) :
    0 < (normalizedMargins hex i).1.val ∧ 0 < (normalizedMargins hex i).2.val := by
  have lower (a : BoxFamily) (h : (a.atInput default).ok && decide (0 < (a.atInput default).lo)) :
      0 < (a.atInput i).val := by
    apply lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ ((0:ℚ):ℝ))
    apply lower_of_check
    obtain ⟨l,_,k⟩ := a.independent i default
    rwa [l,k]
  have check (h : Bool) : 0 < ((budgetProgram h).1.atInput i).val ∧
      0 < ((budgetProgram h).2.atInput i).val := by
    cases h
    · exact ⟨lower (budgetProgram false).1 (by decide +kernel),
        lower (budgetProgram false).2 (by decide +kernel)⟩
    · exact ⟨lower (budgetProgram true).1 (by decide +kernel),
        lower (budgetProgram true).2 (by decide +kernel)⟩
  exact check hex

end GammaMeasure.UniformLaw
