module
public import GammaDegreeCoverage
import all GammaDegreeCoverage
public import GammaDiskShape
import all GammaDiskShape
public meta import Lean

/-! The complete row data in the publicly replayable disk certificate. -/
public section
open Lean
namespace GammaMeasure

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
