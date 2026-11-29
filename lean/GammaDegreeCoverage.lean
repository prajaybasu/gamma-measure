module
public import GammaRootHeight
public meta import Lean

/-! The degree intervals and their slopes are read from the release certificate.
Numeral reflection checks the contiguous cover in the kernel. -/
public section
open Lean
namespace GammaMeasure

private meta def diskCertificateText : String := include_str "disk-certificate.json"

private meta def extractDegreeRows (table : String) : Except String (List (ℕ × ℕ × ℕ)) := do
  let doc ← Json.parse diskCertificateText
  let cellList ← (← (← doc.getObjVal? table).getObjVal? "cells").getArr?
  cellList.toList.mapM fun cell => do
    let lo ← (← cell.getArrVal? 0).getNat?
    let hi ← (← cell.getArrVal? 1).getNat?
    let slope ← (← cell.getArrVal? 8).getNat?
    pure (lo,hi,slope)

open Elab Term in
elab "degreeRows% " s:str : term => do
  match extractDegreeRows s.getString with
  | .error msg => throwError "{msg}"
  | .ok xs => return toExpr xs

def quarterDegreeRows : List (ℕ × ℕ × ℕ) := degreeRows% "quarter"
def thirdDegreeRows : List (ℕ × ℕ × ℕ) := degreeRows% "third"

def coversDegrees (D K : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | next, [] => next == D+1
  | next, (lo,hi,s)::rows =>
    (next == lo && lo ≤ hi && s ≤ K*lo) && coversDegrees D K (hi+1) rows

theorem covered_degree {D K next d : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (check : coversDegrees D K next rows = true) (low : next ≤ d) (high : d ≤ D) :
    ∃ row ∈ rows, row.1≤d ∧ d≤row.2.1 ∧ row.2.2≤K*d := by
  induction rows generalizing next with
  | nil => simp [coversDegrees] at check; omega
  | cons row tail ih =>
    rcases row with ⟨l,h,s⟩
    simp only [coversDegrees,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at check
    obtain ⟨⟨⟨rfl,lh⟩,bound⟩,tailCheck⟩ := check
    by_cases h₁ : d≤h
    · exact ⟨_,List.mem_cons_self,low,h₁,bound.trans (Nat.mul_le_mul_left _ low)⟩
    · obtain ⟨e,he,ok⟩ := ih tailCheck (by omega)
      exact ⟨e,List.mem_cons_of_mem _ he,ok⟩

set_option maxRecDepth 10000 in
theorem quarter_degree_cover : coversDegrees 51798194527 3269750364 1 quarterDegreeRows=true :=
  by decide

set_option maxRecDepth 10000 in
theorem third_degree_cover : coversDegrees 30285331547 2547390562 1 thirdDegreeRows=true := by
  decide

/-- The conclusion needed separately for a single disk-interpolation row. -/
def DiskRowSeparation (row : ℕ × ℕ × ℕ) (square : Bool) (x y : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (H : ℝ),
    Module.finrank ℚ F ≤ row.2.1 → 1000000 ≤ H → absAffLogHeight α ≤ H →
    Real.exp (-(row.2.2:ℝ)*H) ≤ max ‖((α 0:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 1‖

theorem period_pair_from_rows {D K : ℕ} (rows : List (ℕ × ℕ × ℕ)) (sq : Bool) (x y : ℝ)
    (cov : coversDegrees D K 1 rows = true)
    (each : ∀ r ∈ rows, DiskRowSeparation r sq x y) : PeriodPairSeparation D sq x y K := by
  intro F nf α d H hdim hd hH height
  have dp : 1 ≤ d := Module.finrank_pos.trans_le hdim
  obtain ⟨r,hr,_,hhi,hs⟩ := covered_degree cov dp hd
  apply le_trans _ (each r hr F α H (hdim.trans hhi) hH height)
  apply Real.exp_le_exp.mpr
  have bound : (r.2.2:ℝ) ≤ (K:ℝ)*d := by exact_mod_cast hs
  nlinarith [mul_le_mul_of_nonneg_right bound (by linarith : 0≤H)]

theorem quarter_exponent_from_disk_rows (diaz : DiazAt quarterXi)
    (rows : ∀ r ∈ quarterDegreeRows, DiskRowSeparation r true quarterXi (Real.Gamma (1 / 4)))
    (ε : ℝ) (positive : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((701934971139715373915:ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  apply quarter_exponent_of_separation diaz _ ε positive
  exact separation_from_period_pair _ true _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows quarterDegreeRows true _ _ quarter_degree_cover rows)

theorem third_exponent_from_disk_rows (diaz : DiazAt thirdXi)
    (rows : ∀ r ∈ thirdDegreeRows, DiskRowSeparation r false thirdXi (Real.Gamma (1 / 3)))
    (ε : ℝ) (positive : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((319102607999910413669:ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  apply third_exponent_of_separation diaz _ ε positive
  exact separation_from_period_pair _ false _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows thirdDegreeRows false _ _ third_degree_cover rows)

end GammaMeasure
