module
public import GammaChartSeparation
public import GammaReplayGeometry
public import GammaDiskCells
import all GammaDegreeCoverage
import all GammaDiskCells

/-! Irrationality-measure bounds using the tabulated disk certificate. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real Complex Filter NumberField LSG.Weierstrass
open scoped Topology

theorem quarter_rows_of_replay (data : DiskThetaInput false) (rs : PrimeEstimate)
    (replay : ∀ c ∈ quarterDiskCells, c.Replay false) :
    ∀ r ∈ quarterDegreeRows, DiskRowSeparation r true quarterXi (Real.Gamma (1/4)) := by
  rw [← quarter_cell_projection]
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have valid := List.all_eq_true.mp disk_cell_shapes.2.2.1 c hc
  apply separation_of_cell_margins false c valid _ data rs
  apply (replay c hc).margins data.period valid <;> simp [DiskCell.valid] at valid <;> grind

theorem third_rows_of_replay (data : DiskThetaInput true) (rs : PrimeEstimate)
    (replay : ∀ c ∈ thirdDiskCells, c.Replay true) :
    ∀ r ∈ thirdDegreeRows, DiskRowSeparation r false thirdXi (Real.Gamma (1/3)) := by
  rw [← third_cell_projection]
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have valid := List.all_eq_true.mp disk_cell_shapes.2.2.2 c hc
  apply separation_of_cell_margins true c valid _ data rs
  apply (replay c hc).margins data.period valid <;> simp [DiskCell.valid] at valid <;> grind

theorem quarter_release_exponent (data : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (replay : ∀ c ∈ quarterDiskCells, c.Replay false)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((701934971139715373915:ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent_from_disk_rows diaz (quarter_rows_of_replay data primes replay) ε hε

theorem third_release_exponent (data : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (replay : ∀ c ∈ thirdDiskCells, c.Replay true)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((319102607999910413669:ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent_from_disk_rows diaz (third_rows_of_replay data primes replay) ε hε

theorem quarter_release_effective (data : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (replay : ∀ c ∈ quarterDiskCells, c.Replay false)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (red : a.natAbs.Coprime q)
    (high : 1000000 ≤ rationalLogHeight a q) :
    Real.exp (-(701934971139715373915:ℝ)*rationalLogHeight a q) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  rw [abs_sub_comm]
  apply quarter_effective_of_separation _ _ high diaz
  exact separation_from_period_pair _ true _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows quarterDegreeRows true _ _ quarter_degree_cover
      (quarter_rows_of_replay data primes replay)) a q red hq high

theorem third_release_effective (data : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (replay : ∀ c ∈ thirdDiskCells, c.Replay true)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (red : a.natAbs.Coprime q)
    (high : 1000000 ≤ rationalLogHeight a q) :
    Real.exp (-(319102607999910413669:ℝ)*rationalLogHeight a q) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  rw [abs_sub_comm]
  apply third_effective_of_separation _ _ high diaz
  exact separation_from_period_pair _ false _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows thirdDegreeRows false _ _ third_degree_cover
      (third_rows_of_replay data primes replay)) a q red hq high
end GammaMeasure
