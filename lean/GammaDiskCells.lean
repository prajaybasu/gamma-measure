module
public import GammaDegreeCoverage
import all GammaDegreeCoverage
public import GammaRowDimensions
public meta import Lean

/-! The complete row data in the publicly replayable disk certificate. -/
public section
open Lean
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

private meta def parseCells (name : String) : Except String (List (List ℕ)) := do
  let doc ← Json.parse (include_str "disk-certificate.json")
  let cells ← (← (← doc.getObjVal? name).getObjVal? "cells").getArr?
  cells.toList.mapM fun cell => do
    let fields ← cell.getArr?
    if fields.size != 12 then throw "Expected twelve integer entries per disk cell"
    fields.toList.mapM Json.getNat?

open Elab Term in
elab "diskCells% " name:str : term => do
  let .ok values := parseCells name.getString | throwError "Invalid disk cell table"
  let rows := values.map fun xs =>
    mkAppN (mkConst ``DiskCell.mk) (xs.map toExpr).toArray
  Meta.mkListLit (mkConst ``DiskCell) rows

set_option maxRecDepth 20000 in
def quarterDiskCells : List DiskCell := diskCells% "quarter"
set_option maxRecDepth 20000 in
def thirdDiskCells : List DiskCell := diskCells% "third"

set_option maxRecDepth 20000 in
theorem quarter_cell_projection : quarterDiskCells.map DiskCell.degreeTriple = quarterDegreeRows
    := by decide

set_option maxRecDepth 20000 in
theorem third_cell_projection : thirdDiskCells.map DiskCell.degreeTriple = thirdDegreeRows := by
  decide

set_option maxRecDepth 20000 in
theorem disk_cell_shapes :
    quarterDiskCells.length = 454 ∧ thirdDiskCells.length = 443 ∧
    quarterDiskCells.all DiskCell.valid = true ∧ thirdDiskCells.all DiskCell.valid = true := by
      decide

end GammaMeasure
