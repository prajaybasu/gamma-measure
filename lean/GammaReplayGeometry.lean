module
public import GammaCellSeparation
import all GammaDiskCells

/-! Identification of the interval verifier's numerical disk geometry with
the moments and Weil functions in the separation theorem. -/
@[expose] public noncomputable section
namespace GammaMeasure.DiskCell
open Real Finset

structure Counts (c : DiskCell) (hex : Bool) : Prop where
  count : (c.I hex).card = c.nodes
  energy : ∑ i ∈ c.I hex, diskEnergy hex i.1 i.2 = (c.sumEnergy:ℤ)
  ordinateAbs : |∑ i ∈ c.I hex, ordinate hex i.2| = (c.sumOrdinate:ℤ)

def meanRadius (c : DiskCell) (hex : Bool) :=
  chartOmega hex*sqrt ((c.sumEnergy:ℝ)/(36*c.nodes))

def centerRadius (c : DiskCell) (hex : Bool) :=
  chartOmega hex*c.sumOrdinate*nodeScale hex/(6*c.nodes)

def squaredDistance (c : DiskCell) (hex : Bool) (R : ℝ) :=
  R^2+(c.meanRadius hex)^2+2*R*c.centerRadius hex

theorem numeric_moments (c : DiskCell) (hex : Bool) (counts : c.Counts hex) (hp : 2 ≤ chartOmega
    hex) :
    diskMu1 (c.I hex) (node hex) = c.centerRadius hex ∧
    diskMu2 (c.I hex) (node hex) = (c.meanRadius hex)^2 := by
  have h := column_first_moment hex (show 0≤chartOmega hex by linarith) c.rows c.width
  change diskMu1 (c.I hex) _ = _*_*|((∑ i ∈ c.I hex, ordinate hex i.2:ℤ):ℝ)|/(6*((c.I
      hex).card:ℝ)) at h
  have ha := congrArg (fun v : ℤ => (v:ℝ)) counts.ordinateAbs
  rw [Int.cast_abs,Int.cast_natCast] at ha
  constructor
  · rw [node,h,ha,counts.count]; unfold centerRadius; ring
  · rw [node,column_second_moment,counts.count,counts.energy]
    unfold meanRadius
    push_cast
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring

def numericGain (c : DiskCell) (hex : Bool) :=
  let i := c.inner hex
  let o := c.outer hex
  let mean := c.meanRadius hex
  c.nodes*(log o-log (c.squaredDistance hex i)/2 - i*c.centerRadius hex/o^2 -
    (i*mean/o^2)^2/(2*(1-i*c.radius hex/o^2)))

def numericCardinal (c : DiskCell) (hex : Bool) (R : ℝ) :=
  let N : ℝ := c.nodes
  let n := c.nodes-1
  (N-1)*log (N*c.squaredDistance hex R/(N-1))/2+log (R+c.radius hex)-
    ((n:ℝ)*log (chartOmega hex)+certificateNeighborSum .logarithm hex n)

theorem numeric_geometry (c : DiskCell) (hex : Bool) (counts : c.Counts hex) (hp : 2 ≤
    chartOmega hex)
    (iPos : 0 < c.inner hex) (oPos : 0 < c.outer hex) :
    c.gain hex = c.numericGain hex ∧
    ∀ R, diskCardX (c.I hex) (node hex) (c.radius hex) (c.logPrefix hex) R = c.numericCardinal
        hex R := by
  obtain ⟨mom₁,mom₂⟩ := numeric_moments c hex counts hp
  have dist (R : ℝ) : diskV (c.I hex) (node hex) R = c.squaredDistance hex R := by
    rw [diskV,mom₁,mom₂]; rfl
  have center : 0≤c.centerRadius hex := by
    have hs : 0≤nodeScale hex := by cases hex <;> simp [nodeScale]
    have hω : 0≤chartOmega hex := by linarith
    unfold centerRadius
    positivity
  have sd : 0<c.squaredDistance hex (c.inner hex) := by
    unfold squaredDistance
    positivity
  constructor
  · unfold gain numericGain diskGain
    rw [dist,mom₁,mom₂,counts.count,log_div oPos.ne' (Real.sqrt_pos.mpr sd).ne',log_sqrt sd.le]
    ring
  · intro R
    unfold diskCardX logPrefix numericCardinal
    rw [dist,counts.count]
    ring

def numericHermite (c : DiskCell) (hex : Bool) :=
  let n := c.nodes-1
  max (c.numericCardinal hex (c.inner hex)) (c.numericCardinal hex (c.outer hex)-c.numericGain
      hex) +
    certificateNeighborSum .reciprocal hex n/2 + certificateNeighborSum .reciprocalSquare hex n/4 +
    log (2*(c.nodes:ℝ)*c.x^2)/c.x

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

/-- Quantities independently evaluated by verify_disk.py. The three integer
equalities are checked by the vertical scan. Both strict inequalities use
only the twelve row entries, the two period constants, and the finite shell
plus its closed, forward-only integral. -/
structure Replay (c : DiskCell) (hex : Bool) : Prop where
  integralCounts : c.Counts hex
  contraction : c.cost hex+c.growth hex+log 3/c.x < c.numericGain hex
  separation : c.cost hex + (max (c.numericHermite hex+log 64) (c.V*log 64)+c.common hex)+
    log 3/c.x < c.slope/(c.jetScale+1/1000000:ℝ)

theorem Replay.margins {c : DiskCell} {hex : Bool} (data : c.Replay hex)
    (hp : 2 ≤ chartOmega hex) (valid : c.valid = true)
    (nNodes : 2 ≤ c.nodes) (scale : 10 < c.outerTenths) :
    c.Margins hex := by
  have omegaPos : 0<chartOmega hex := by linarith
  have rp : 0≤c.radius hex := by unfold radius; positivity
  have ip : 0<c.inner hex := by unfold inner; linarith
  have kpos : 0<(c.outerTenths:ℝ) := Nat.cast_pos.mpr (by omega)
  have op : 0<c.outer hex := by unfold outer; positivity
  obtain ⟨gg,cc⟩ := numeric_geometry c hex data.integralCounts hp ip op
  have HH : c.hermite hex = c.numericHermite hex := by
    dsimp only [hermite,numericHermite]
    rw [cc,cc,gg,data.integralCounts.count]
  constructor
  · rwa [data.integralCounts.count]
  · have low := (size_bounds_of_valid c valid).1
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  · rw [data.integralCounts.count]
    have n : 2 ≤ (c.nodes:ℝ) := by exact_mod_cast nNodes
    have x := (size_bounds_of_valid c valid).2
    rw [Real.le_log_iff_exp_le (by positivity),show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have e := Real.exp_one_lt_three
    have bound : Real.exp 1*Real.exp 1 ≤ 9 := by
      nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le e.le]
    nlinarith [sq_nonneg (c.x-10),mul_le_mul_of_nonneg_right n (sq_nonneg c.x)]
  · rw [gg]; exact data.contraction
  · rw [HH]; exact data.separation
end GammaMeasure.DiskCell
