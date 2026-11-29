module
public import GammaUniformBudget

/-! Transport of the cardinal interpolation term to units of period times scale. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset

/-- Cancelling the logarithm of the scale against the lattice-neighbour lower bound
leaves a bounded per-node cost. Here `n` is the number of neighbours, and
`V` is the second-moment envelope in scaled coordinates. -/
theorem cardinal_scale {n t ω V R c L : ℝ} (hn : 0 < n) (ht : 0 < t) (ho : 0 < ω)
    (hv : 0 < V) (hc : 0 < c)
    (low : n / 2 * log (n / c) + n * (log (9 / 10) - 1 / 2) - 900 ≤ L) :
    n/2*log ((n+1)*(ω*t)^2*V/n)+log (ω*t*R)-(n*log ω+L) ≤
      t^2*((n/t^2)*(log ((1+(1/t)^2/(n/t^2))*c*V/(n/t^2))/2+
        1/2-log (9/10))+(1/t)^2*(900+log (ω*R*t))) := by
  have h1 : 1+(1/t)^2/(n/t^2) = (n+1)/n := by field_simp
  have h2 : (n+1)*(ω*t)^2*V/n = ω^2*((n+1)/n*c*V/(n/t^2))*(n/c) := by
    field_simp
  have pos : 0 < (n+1)/n*c*V/(n/t^2) := by positivity
  rw [h1,h2,log_mul (by positivity) (by positivity), log_mul (by positivity) pos.ne',
    log_pow, show ω*t*R=ω*R*t by ring]
  have ident (a b : ℝ) : t^2*(n/t^2*a+(1/t)^2*b)=n*a+b := by field_simp
  rw [ident]
  linarith

namespace NormalizedInput

def e (i : NormalizedInput) := 1/i.scale
def x (i : NormalizedInput) := 8000000*i.scale
def bs (i : NormalizedInput) := 54*(36+i.e)
def b (i : NormalizedInput) := i.bs*i.scale
def K (i : NormalizedInput) := (36+i.e)*i.scale+4
def A (i : NormalizedInput) := (9/5)/(54+1/((36+i.e)*i.scale))+1/i.x
def Z (i : NormalizedInput) := 4*i.A*54+3*54/i.x+1/i.x

def lx (hex : Bool) : ℝ := if hex then 0 else log (5/4)
def ρ (i : NormalizedInput) (hex : Bool) :=
  log 4+i.A*lx hex+i.bs*log (4*i.K)/8000000
def col (i : NormalizedInput) (hex : Bool) :=
  i.A*lx hex+i.bs/8+i.bs*log (3*i.K)/8000000
def ell (i : NormalizedInput) := log 4+(103883/100000)*(1+log i.b)
def cost (i : NormalizedInput) (hex : Bool) :=
  let q : ℝ := 5/4
  i.dimension*((1+q)*i.col hex+(i.Z+q)*i.ell)+q*i.ρ hex*i.e^2+
    (1+q)*(i.dimension+i.e^2)*log ((i.A*i.x+1)*(i.b+1))/(2*i.x) + log 3*i.e^2/i.x

def rad (i : NormalizedInput) := 20+i.e/2
def r (i : NormalizedInput) := 20+3*i.e/2
def σ (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  log 8*i.e^2+π*(w+i.e/i.period)^2/(2*latticeSpacing hex)
def cf (i : NormalizedInput) := 2*i.A+i.bs/8000000
def growth (i : NormalizedInput) (hex : Bool) :=
  let w := 4*i.r
  i.cf*i.σ hex w+i.A*log 3*i.e^2+i.bs/8000000*log (1+2*i.period*i.scale*w)*i.e^2
def common (i : NormalizedInput) (hex : Bool) :=
  i.cf*i.σ hex i.r+i.A*lx hex*i.e^2+(log (8/7)+log i.b)*i.e^2/i.x+
    i.bs*log (4*i.K)/8000000*i.e^2

def V (i : NormalizedInput) (w : ℝ) := w^2+i.moment+2*w*i.centroid
def vs (i : NormalizedInput) := 1/(16*i.r)
def gain (i : NormalizedInput) :=
  i.count*(log (4*i.r/sqrt (i.V i.r))-i.vs*i.centroid-i.vs^2*i.moment/(2*(1-i.vs*i.rad)))
def n (i : NormalizedInput) := i.count-i.e^2
def X (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  let c := π/latticeSpacing hex
  i.n*(log ((1+i.e^2/i.n)*c*i.V w/i.n)/2+1/2-log (9/10))+
    i.e^2*(900+log (i.period*(w+i.rad)*i.scale))
def hermite (i : NormalizedInput) (hex : Bool) :=
  max (i.X hex i.r) (i.X hex (4*i.r)-i.gain)+(i.n/8+400*i.e^2)/2+
    (i.n/64+400*i.e^2)/4+log (2*i.count*i.scale^2*i.x*i.x)*i.e^2/i.x
def error (i : NormalizedInput) (hex : Bool) :=
  max (i.hermite hex+log 64*i.e^2) (i.Z*log 64*i.e^2)+i.common hex

end NormalizedInput
open Scalar
theorem normalized_slacks {hex : Bool} {i : NormalizedInput} (v : i.Valid hex) :
    0 < i.gain-i.cost hex-i.growth hex ∧
    0 < (slopeFactor hex:ℝ)-(8+i.e/1000000)*(i.cost hex+i.error hex) := by
  have h := normalized_positive hex i
  have rt (x : Value) : (root x).val = sqrt x.val := rfl
  have lg (x : Value) : (logarithm x).val = log x.val := rfl
  have mx (x y : Value) : (maximum x y).val = max x.val y.val := rfl
  have u : (rangeValue i.scale 48 (maxScale hex)).val = i.scale :=
    rangeValue_val (by simpa using v.t)
  have d : (rangeValue i.dimension 0 1).val = i.dimension :=
    rangeValue_val (by simpa using v.d)
  have m₁ := rangeValue_val (v := i.centroid) (l := 0) (u := centroidHi hex) (by simpa using v.m₁)
  have m₂ := rangeValue_val (v := i.moment) (l := 0) (u := (rmsHi hex)^2) (by simpa using v.m₂)
  have ω := rangeValue_val (v := i.period) (l := 2) (u := 6) (by simpa using v.ω)
  have cnt := rangeValue_val v.n
  cases hex <;>
    simpa only [normalizedMargins, budgetProgram, BoxFamily.at_plus, BoxFamily.at_minus,
      BoxFamily.at_times, BoxFamily.at_divide, BoxFamily.at_sqrt, BoxFamily.at_pow,
      BoxFamily.at_log, BoxFamily.at_max, BoxFamily.at_coord, BoxFamily.at_num,
      BoxFamily.at_constant, slopeFactor, NormalizedInput.e, NormalizedInput.x,
      NormalizedInput.bs, NormalizedInput.b, NormalizedInput.K, NormalizedInput.A,
      NormalizedInput.Z, NormalizedInput.lx, NormalizedInput.ρ, NormalizedInput.col,
      NormalizedInput.ell, NormalizedInput.cost, NormalizedInput.rad, NormalizedInput.r,
      NormalizedInput.σ, NormalizedInput.cf, NormalizedInput.growth, NormalizedInput.common,
      NormalizedInput.V, NormalizedInput.vs, NormalizedInput.gain, NormalizedInput.n,
      NormalizedInput.X, NormalizedInput.hermite, NormalizedInput.error, spacing, latticeSpacing,
      ↓reduceIte, Bool.false_eq_true, val_add, val_mul, val_sub, val_div, val_pow, val_num,
      rat_val, rt, lg, mx, u,d,m₁,m₂,ω,cnt, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Rat.cast_div, Rat.cast_ofNat,
      show piBox.val = π from rfl] using h


/-- Conversion from the scaled coordinates to the physical cell. -/
structure Realization (hex : Bool) (c : DiskCell) (i : NormalizedInput) : Prop where
  tp : 0 < i.scale
  wp : 0 < i.period
  period : chartOmega hex = i.period
  dim : (c.upperDegree:ℝ) = i.dimension*i.scale^2
  card : ((c.I hex).card:ℝ) = i.count*i.scale^2
  count : 2 ≤ (c.I hex).card
  m₁ : diskMu1 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)*i.centroid
  m₂ : diskMu2 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)^2*i.moment
  x : c.x = i.x
  A : c.A = i.A
  Z : c.V = i.Z
  Q : c.Q = 5/4
  rows : (c.rows:ℝ)+4 = i.K
  b : (c.verticalDegree:ℝ) = i.b
  jet : (c.jetScale:ℝ) = 8*i.scale
  rad : c.radius hex = i.period*i.scale*i.rad
  inner : c.inner hex = i.period*i.scale*i.r
  outer : c.outer hex = i.period*i.scale*(4*i.r)
  slope : (c.slope:ℝ) = (slopeFactor hex:ℝ)*i.scale^3

theorem realize {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    Realization hex (cell hex d) (physicalInput hex d) := by
  let t : ℝ := scale d
  let ω := chartOmega hex
  let c := cell hex d
  have h : 0 < t := by
    have h : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    linarith
  have o : 0 < ω := by
    have := (chart_period_bounds hex).1
    dsimp [ω]; linarith
  have hrow : 0 < (36*t+1) := by positivity
  have eqb : (36+1/t)*t=36*t+1 := by field_simp
  have eqA : (9/5:ℝ)*(36*t+1)/(54*(36*t+1)+1) =
      (9/5)/(54+1/((36+1/t)*t)) := by
    rw [eqb]
    have den : 54+1/(36*t+1) ≠ 0 := by positivity
    have den' : 54*(36*t+1)+1 ≠ 0 := by positivity
    field_simp
  have card : 2 ≤ (c.I hex).card := by
    let v := physical_valid hd cap
    have hn := v.n.1
    have l : (2:ℝ) ≤ countLo hex := by cases hex <;> norm_num [countLo]
    change (countLo hex:ℝ) ≤ ((c.I hex).card:ℝ)/t^2 at hn
    have b := (le_div_iff₀ (sq_pos_of_pos h)).mp (l.trans hn)
    have ht : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    exact_mod_cast (by nlinarith [sq_nonneg (t-1)] : (2:ℝ) ≤ (c.I hex).card)
  have hx : (cell hex d).x = (physicalInput hex d).x := by
    change (((8*scale d:ℕ):ℝ)*1000000) = 8000000*t
    push_cast; dsimp [t]; ring
  have ha : (cell hex d).A = (physicalInput hex d).A := by
    unfold DiskCell.A NormalizedInput.A
    rw [hx]
    congr 1
    change (18:ℝ)/10*((36*scale d+1:ℕ):ℝ)/(((54*(36*scale d+1):ℕ):ℝ)+1) = _
    push_cast
    rw [show (18:ℝ)/10 = 9/5 by norm_num]
    exact eqA
  constructor
  · exact h
  · exact o
  · rfl
  · change (d:ℝ) = d/t^2*t^2; field_simp
  · change ((c.I hex).card:ℝ) = ((c.I hex).card:ℝ)/t^2*t^2; field_simp
  · exact card
  · change _ = (ω*t)*(_/(ω*t)); field_simp
  · change _ = (ω*t)^2*(_/(ω*t)^2); field_simp
  · exact hx
  · exact ha
  · unfold DiskCell.V NormalizedInput.Z
    rw [hx,ha]
    change (4*_ * ((54*(36*scale d+1):ℕ):ℝ) +
      3*((54*(36*scale d+1):ℕ):ℝ)/(8000000*t)) /
        ((36*scale d+1:ℕ):ℝ) + 1/(8000000*t) = _
    push_cast
    change (4*_ * (54*(36*t+1))+3*(54*(36*t+1))/(8000000*t))/(36*t+1)+1/(8000000*t) =
      4*(physicalInput hex d).A*54+3*54/(8000000*t)+1/(8000000*t)
    field_simp
  · norm_num [DiskCell.Q,DiskCell.rankRatio,cell]
  · change ((36*scale d+1:ℕ):ℝ)+4=((36+1/t)*t)+4
    rw [eqb]; push_cast; rfl
  · change ((54*(36*scale d+1):ℕ):ℝ)=54*(36+1/t)*t
    rw [mul_assoc,eqb]; push_cast; rfl
  · change ((8*scale d:ℕ):ℝ)=8*t
    push_cast; rfl
  · change ω*((40*scale d+1:ℕ):ℝ)/2=ω*t*(20+(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ω*((40*scale d+1:ℕ):ℝ)/2+ω=ω*t*(20+3*(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change (ω*((40*scale d+1:ℕ):ℝ)/2+ω)*40/10=ω*t*(4*(20+3*(1/t)/2))
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ((slopeFactor hex*(scale d)^3:ℕ):ℝ) = _*t^3
    push_cast; rfl

end GammaMeasure.UniformLaw
