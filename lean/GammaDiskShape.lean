module
public import GammaRowDimensions
public import GammaRootHeight

/-! The disk parameters and single-disk conclusion shared by the analytic and tabulated bounds. -/
public section
namespace GammaMeasure

structure DiskCell where
  lowerDegree : ℕ
  upperDegree : ℕ
  rows : ℕ
  width : ℕ
  verticalDegree : ℕ
  rankTenths : ℕ
  outerTenths : ℕ
  jetScale : ℕ
  slope : ℕ
  nodes : ℕ
  sumEnergy : ℕ
  sumOrdinate : ℕ
  deriving DecidableEq, Repr

def DiskCell.degreeTriple (c : DiskCell) : ℕ × ℕ × ℕ :=
  (c.lowerDegree, c.upperDegree, c.slope)

def DiskCell.valid (c : DiskCell) : Bool :=
  c.lowerDegree > 0 && c.lowerDegree ≤ c.upperDegree && c.rows % 2 == 1 &&
    c.width % 2 == 1 && 3 ≤ c.rows && c.rows ≤ c.width && c.width ≤ 200000000 &&
    c.rows ≤ c.verticalDegree && 10 < c.rankTenths && 10 < c.outerTenths &&
    0 < c.jetScale && 0 < c.slope && 1 < c.nodes && 0 < c.sumEnergy

/-- The conclusion needed separately for a single disk-interpolation row. -/
@[expose] def DiskRowSeparation (row : ℕ × ℕ × ℕ) (square : Bool) (x y : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (H : ℝ),
    Module.finrank ℚ F ≤ row.2.1 → 1000000 ≤ H → absAffLogHeight α ≤ H →
    Real.exp (-(row.2.2:ℝ)*H) ≤ max ‖((α 0:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 1‖

end GammaMeasure
