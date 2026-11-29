module
public import GammaEntryBudgets
public import GammaDiskShape
import all GammaDiskShape

/-! From two certified scalar margins on a degree cell to separation at every
admissible height. All shape parameters are fixed before the height varies. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real Finset NumberField LSG.Weierstrass
namespace DiskCell

def I (c : DiskCell) (hex : Bool) := diskColumns hex c.rows c.width
def node (hex : Bool) := columnNode hex (chartOmega hex)
def radius (c : DiskCell) (hex : Bool) := chartOmega hex*c.width/2
def inner (c : DiskCell) (hex : Bool) := c.radius hex+chartOmega hex
def outer (c : DiskCell) (hex : Bool) := c.inner hex*c.outerTenths/10
def rankRatio (c : DiskCell) : ℝ := (c.rankTenths:ℝ)/10
def x (c : DiskCell) : ℝ := c.jetScale*1000000
def A (c : DiskCell) := c.rankRatio*c.rows/(c.verticalDegree+1)+1/c.x
def V (c : DiskCell) := (4*c.A*c.verticalDegree+3*c.verticalDegree/c.x)/c.rows+1/c.x
def Q (c : DiskCell) := 1/(c.rankRatio-1)
def logPrefix (c : DiskCell) (hex : Bool) :=
  let n := (c.I hex).card-1
  (n:ℝ)*log (chartOmega hex)+certificateNeighborSum .logarithm hex n
def gain (c : DiskCell) (hex : Bool) := diskGain (c.I hex) (node hex) (c.radius hex) (c.inner
    hex) (c.outer hex)
def dimRate (c : DiskCell) := log ((c.A*c.x+1)*(c.verticalDegree+1))/c.x
def height (c : DiskCell) (hex : Bool) (z : ℝ) :=
  heightRate hex c.rows c.verticalDegree c.jetScale c.A c.x z
def initial (c : DiskCell) (hex : Bool) := initialRate hex c.rows c.verticalDegree c.A c.x
def cost (c : DiskCell) (hex : Bool) :=
  c.upperDegree*(c.height hex c.V+c.Q*c.height hex 1)+c.Q*c.initial hex+
    (1+c.Q)*(c.upperDegree+1)*c.dimRate/2
def logSigma (hex : Bool) (R : ℝ) := log 8+π*(R+1)^2/(2*latticeSpacing hex*(chartOmega hex)^2)
def growth (c : DiskCell) (hex : Bool) :=
  outerRate c.verticalDegree c.A c.x (c.outer hex) (logSigma hex (c.outer hex))
def common (c : DiskCell) (hex : Bool) :=
  commonErrorRate hex c.rows c.verticalDegree c.A c.x (logSigma hex (c.inner hex))
def hermite (c : DiskCell) (hex : Bool) :=
  let I := c.I hex
  let n := I.card-1
  let X := diskCardX I (node hex) (c.radius hex) (c.logPrefix hex)
  max (X (c.inner hex)) (X (c.outer hex)-c.gain hex) +
    certificateNeighborSum .reciprocal hex n/2 + certificateNeighborSum .reciprocalSquare hex n/4 +
    log (2*(I.card:ℝ)*c.x^2)/c.x

/-- All conditions here have fixed numerical arguments. No number field,
height, approximating point, or analytic interpolation function is an input. -/
structure Margins (c : DiskCell) (hex : Bool) : Prop where
  count : 2 ≤ (c.I hex).card
  smallDimension : 1 ≤ log ((c.A*c.x+1)*(c.verticalDegree+1))
  smallHermite : 2 ≤ log (2*((c.I hex).card:ℝ)*c.x^2)
  contraction : c.cost hex+c.growth hex+log 3/c.x < c.gain hex
  separation : c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
    c.slope/(c.jetScale+1/1000000:ℝ)

theorem logSigma_nonneg (hex : Bool) (R : ℝ) : 0≤logSigma hex R := by
  unfold logSigma
  have h := spacing_pos hex
  positivity

/-- Positive jet scale and the row shape already imply the two size tests. -/
theorem size_bounds_of_valid (c : DiskCell) (valid : c.valid = true) :
    8 < (c.A * c.x + 1) * (c.verticalDegree + 1) ∧ 10 < c.x := by
  have hs : 0 < c.jetScale ∧ 0 < c.rankTenths ∧ 0 < c.rows ∧ 3 ≤ c.verticalDegree := by
    simp [DiskCell.valid] at valid
    omega
  obtain ⟨hs, hr, hm, hb⟩ := hs
  have scale : (1 : ℝ) ≤ c.jetScale := by exact_mod_cast hs
  have order : 10 < c.x := by unfold x; linarith
  have hx : c.x ≠ 0 := by linarith
  have hb' : (3 : ℝ) ≤ c.verticalDegree := by exact_mod_cast hb
  have denom : (c.verticalDegree : ℝ) + 1 ≠ 0 := by positivity
  have pos : 0 < c.rankRatio * c.rows * c.x := by
    unfold rankRatio
    exact mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hr) (by norm_num))
      (Nat.cast_pos.mpr hm)) (by linarith)
  have identity : (c.A * c.x + 1) * (c.verticalDegree + 1) =
      c.rankRatio * c.rows * c.x + 2 * (c.verticalDegree + 1) := by
    unfold A
    field_simp
    ring
  exact ⟨identity ▸ (by linarith), order⟩

end DiskCell

theorem chart_separation_at_height (c : DiskCell) (hex sign : Bool) (ok : c.valid = true)
    (margins : c.Margins hex) {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (params : Fin 2 → K) (nonzero : params 0 ≠ 0) (H Δ : ℝ)
    (Hmin : 1000000 ≤ H) (height : absAffLogHeight params ≤ H)
    (degree : (Module.finrank ℚ K : ℝ) ≤ c.upperDegree)
    (rs : ∀ n : ℕ, log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n)
    (period : 2≤chartOmega hex)
    (sgn : hex=true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (params k)‖ ≤ 4) (beta : ‖chartBeta hex‖≤4) (theta : ‖chartTheta hex‖≤2)
    (dx : ‖chartBeta hex-φ (params 0)‖≤Δ) (dy : ‖chartTheta hex-φ (params 1)‖≤Δ)
    (sigmaBound : ∀ (R : ℝ), 0≤R → ∀ z : ℂ, ‖z‖≤R+1 →
      ‖sigma (chartPeriods hex) z‖ ≤ exp (DiskCell.logSigma hex R)) :
    exp (-(c.slope:ℝ)*H)<Δ := by
  obtain ⟨loD,hiD,odd,oddW,size,width,widthMax,vb,rankScale,outerScale,tau,slope,nn,_⟩ :
    0<c.lowerDegree ∧ c.lowerDegree≤c.upperDegree ∧ c.rows%2=1 ∧ c.width%2=1 ∧
    3≤c.rows ∧ c.rows≤c.width ∧ c.width≤200000000 ∧ c.rows≤c.verticalDegree ∧
    10<c.rankTenths ∧ 10<c.outerTenths ∧ 0<c.jetScale ∧ 0<c.slope ∧ 1<c.nodes ∧ 0<c.sumEnergy := by
      simpa [DiskCell.valid,and_assoc] using ok
  let M := c.rows
  let b := c.verticalDegree
  let t := initialOrder c.jetScale H
  let a := horizontalDegree c.rankRatio M b t
  let T := finalOrder M a b
  have τpos : 0<(c.jetScale:ℝ) := by exact_mod_cast tau
  have hrank : 1<c.rankRatio := by
    unfold DiskCell.rankRatio
    exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast rankScale)
  have mpos : 0<M := by dsimp [M]; omega
  have bpos : 1≤b := by dsimp [b]; omega
  have xp : 0<c.x := by unfold DiskCell.x; positivity
  have aPos : 0≤c.A := by have := hrank.le; unfold DiskCell.A; positivity
  have vPos : 0≤c.V := by unfold DiskCell.V; positivity
  have qPos : 0≤c.Q := by apply one_div_nonneg.mpr; linarith
  obtain ⟨low,tall,hA,hV,hQ⟩ := row_rounding H 1000000 c.jetScale c.rankRatio M b
    (by norm_num) Hmin τpos hrank mpos vb
  change c.x ≤ (t:ℝ) at low
  change (t:ℝ) ≤ _ at tall
  change (a:ℝ) ≤ c.A*t at hA
  change (T:ℝ) ≤ c.V*t at hV
  have tpos : 0<t := Nat.cast_pos.mp (xp.trans_le low)
  obtain ⟨_,cap,orders⟩ := row_capacity c.rankRatio M b t hrank mpos vb tpos
  let _ : NeZero M := ⟨mpos.ne'⟩
  let _ : NeZero T := ⟨(tpos.trans orders).ne'⟩
  have rowRank := row_rank_cutoff mpos a b
  have dpos := (norm_nonneg _).trans dx
  have hH : (c.jetScale:ℝ)*H ≤ t := Nat.le_ceil _
  have Rpos : 0 ≤ c.radius hex := by dsimp [DiskCell.radius]; positivity
  have innerpos : 0<c.inner hex := by unfold DiskCell.inner; linarith
  have radii : c.inner hex < c.outer hex := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast outerScale) innerpos
  let e₀ := log 64+c.common hex
  let e₁ := c.V*log 64+c.common hex
  let G := diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
      (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) t
  have hheight (z : ℝ) (hz : 0≤z) : 0≤c.height hex z := by
    have lb := log_nonneg (by exact_mod_cast bpos : (1:ℝ)≤b)
    have lx := log_nonneg (xFactor_one hex)
    have l4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤3*((M:ℝ)+4))
    change 0 ≤ z*(log 4+1.03883*(1+log b))+c.A*log (xFactor hex)+b/c.jetScale+b*log
        (3*((M:ℝ)+4))/c.x
    positivity
  have hi : 0≤c.initial hex := by
    have lx := log_nonneg (xFactor_one hex)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤4*((M:ℝ)+4))
    change 0≤log 4+c.A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/c.x
    positivity
  have h₀ := hheight 1 zero_le_one
  have tnon : 0≤(t:ℝ) := by positivity
  have det := chart_disk_determinant φ hex sign params nonzero odd size width vb rowRank cap
      orders.le
    H c.upperDegree (t*c.height hex 1) (t*c.height hex c.V) (t*c.initial hex)
    (c.inner hex) (c.outer hex) (exp (DiskCell.logSigma hex (c.inner hex)))
    (exp (DiskCell.logSigma hex (c.outer hex))) Δ (exp (t*e₀)) (exp (t*e₁)) (exp (t*c.growth hex))
    height degree (mul_nonneg tnon h₀) (mul_nonneg tnon hi) (exp_pos _).le (exp_pos _).le
        (exp_pos _) rs period margins.count
    (by unfold DiskCell.inner DiskCell.radius; linarith) radii sgn near beta theta dx dy
    (exp_pos _).le (exp_pos _).le
    (fun z hz => sigmaBound _ innerpos.le z (by linarith)) (sigmaBound _ (innerpos.trans radii).le)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by simpa using
        (Nat.cast_le.mpr hk.le : (k:ℝ)≤t)) hA)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by
      simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV) hA)
    (fun k hk => normalized_entry_norm hex xp low (by exact_mod_cast hk.le) hA)
    (fun k hk => by
      split
      · rename_i h
        simpa only [e₀,DiskCell.common,one_mul] using normalized_entry_error hex xp low hA
            (DiskCell.logSigma_nonneg ..)
          bpos (z:=1) (by simpa using (Nat.cast_le.mpr h.le : (k:ℝ)≤t))
      · exact normalized_entry_error hex xp low hA (DiskCell.logSigma_nonneg ..)
          bpos (by simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV))
    (normalized_outer_bound xp low hA (innerpos.trans radii).le (DiskCell.logSigma_nonneg ..))
  let L := (a+1)*(b+1)
  let q := ((M*t:ℕ):ℝ)/((L:ℝ)-(M*t:ℕ))
  have qnon : 0≤q := by apply div_nonneg (by positivity); exact sub_nonneg.mpr (Nat.cast_le.mpr
      cap.le)
  have dim : log (L:ℝ) ≤ t*c.dimRate := by
    have v := row_log_dimension xp low aPos (Nat.cast_nonneg a) (by positivity : 0<(b:ℝ)+1) hA
        margins.smallDimension
    have up := (div_le_iff₀ (xp.trans_le low)).mp v
    simpa [DiskCell.dimRate,L,mul_comm] using up
  have dp : 0≤c.dimRate := div_nonneg (by linarith [margins.smallDimension]) xp.le
  have cost := row_determinant_cost tnon (Nat.cast_nonneg c.upperDegree) qnon hQ h₀ hi dp
    (le_refl (t*c.height hex c.V)) (le_refl (t*c.height hex 1)) (le_refl (t*c.initial hex)) dim
  have gn := Finset.card_pos.mp (Nat.zero_lt_of_lt margins.count)
  have g := uniform_diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
    (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) c.x t gn xp low tpos
        margins.smallHermite
  change log G ≤ t*c.hermite hex at g
  have GG : 0<G := by unfold G diskG0; positivity
  have early : G*exp (t*e₀) ≤ exp (t*(c.hermite hex+e₀)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul GG.ne' (exp_pos _).ne',log_exp]; linarith
  apply separation_from_disk_margins xp low (by positivity) tall (Nat.cast_nonneg c.slope) dpos det
    cost le_rfl early le_rfl margins.contraction
  change c.cost hex + max (c.hermite hex+e₀) e₁ + log 3/c.x < _
  dsimp only [e₀,e₁]
  rw [← add_assoc, max_add_add_right]
  exact margins.separation
end GammaMeasure
