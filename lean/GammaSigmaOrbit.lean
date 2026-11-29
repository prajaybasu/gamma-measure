module
public import GammaCellSeparation
public import GammaChartScalars
public import GammaShiftedSigma
import Mathlib.Analysis.Real.Pi.Bounds

/-! Finite orbit and scalar inequalities for the direct sigma growth estimate. -/
@[expose] public noncomputable section
open Complex LSG.Weierstrass Filter
open scoped Topology

namespace GammaSigmaOrbit

theorem pair (u : ℂ) :
    weierstrassFactor u * weierstrassFactor (-u) = (1-u^2)*Complex.exp (u^2) := by
  unfold weierstrassFactor
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · ring
  · congr 1
    ring

theorem square_orbit (u : ℂ) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (I*u) * weierstrassFactor (-(I*u))) = 1-u^4 := by
  rw [pair, pair, mul_pow, Complex.I_sq, neg_one_mul, mul_mul_mul_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one]
  ring

theorem hex_orbit (r u : ℂ) (hr : r ^ 2 + r + 1 = 0) :
    (weierstrassFactor u * weierstrassFactor (-u)) *
      (weierstrassFactor (r*u) * weierstrassFactor (-(r*u))) *
      (weierstrassFactor (r^2*u) * weierstrassFactor (-(r^2*u))) = 1-u^6 := by
  have cube : r^3=1 := by linear_combination (r-1)*hr
  have four : r^4=r := by linear_combination r*cube
  have six : r^6=1 := by linear_combination (r^3+1)*cube
  rw [pair, pair, pair]
  have rearr (a b c d e f : ℂ) : a*b*(c*d)*(e*f) = a*c*e*(b*d*f) := by ring
  rw [rearr, ← Complex.exp_add, ← Complex.exp_add]
  have hz : u^2+(r*u)^2+(r^2*u)^2=0 := by
    linear_combination u^2*(hr+four)
  rw [hz, Complex.exp_zero, mul_one]
  linear_combination (-u^2+u^4)*hr + (-u^2+u^4)*four + (u^4-u^6)*six

theorem orbit_product_le {ι : Type*} (S : Finset ι) (u : ι → ℂ) (d : ℕ) :
    ‖∏ i ∈ S, (1-u i^d)‖ ≤ Real.exp (∑ i ∈ S, ‖u i‖^d) := by
  rw [norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  calc
    ‖1-u i^d‖ ≤ ‖(1:ℂ)‖+‖u i^d‖ := norm_sub_le ..
    _ = 1+‖u i‖^d := by simp
    _ ≤ Real.exp _ := by linarith [Real.add_one_le_exp (‖u i‖^d)]

theorem square_scalar (r : ℝ) (hr : r ^ 2 ≤ 1 / 2) : 3 * r^4 ≤ Real.pi / 2 * r^2 := by
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Real.pi_gt_three.le)]

theorem hex_scalar (r : ℝ) (hr : r ^ 2 ≤ 3 / 4) :
    (64/27)*(5/4)*r^6 ≤ Real.pi/Real.sqrt 3*r^2 := by
  have h₄ : r^4≤(3/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤3/4+r^2 by positivity)]
  have hs : Real.sqrt 3 ≤ 9/5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hπ : (5/3:ℝ) ≤ Real.pi / Real.sqrt 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₄),
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hπ)]

/-- Telescoping costs of all shells through radius N, including the first shell. -/
theorem radial_shell_budgets (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^3) + 1/(2*((N:ℝ)+1)^2) ≤ 3/2 ∧
    (∑ i ∈ Finset.range (N+1), 1/((i:ℝ)+1)^5) + 1/(4*((N:ℝ)+1)^4) ≤ 5/4 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rcases ih with ⟨ih3, ih5⟩
    have step3 : 1/((n:ℝ)+2)^3 + 1/(2*((n:ℝ)+2)^2) ≤ 1/(2*((n:ℝ)+1)^2) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    have step5 : 1/((n:ℝ)+2)^5 + 1/(4*((n:ℝ)+2)^4) ≤ 1/(4*((n:ℝ)+1)^4) := by
      field_simp
      ring_nf
      nlinarith [sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 5,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 7]
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
    push_cast
    simp only [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    constructor <;> linarith

theorem hex_squared_length (m n : ℝ) :
    3*m^2 ≤ 4*(m^2-m*n+n^2) ∧ 3*n^2 ≤ 4*(m^2-m*n+n^2) ∧
      3*(m-n)^2 ≤ 4*(m^2-m*n+n^2) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (m-2*n), sq_nonneg (2*m-n), sq_nonneg (m+n)]


/-- Upper count for a shell via explicit faces parameterized by 0 ≤ u < N. -/
def squareFace (N u : ℤ) : Fin 8 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N)
  | 3 => (-N, N-u)
  | 4 => (-N, -u)
  | 5 => (u-N, -N)
  | 6 => (u, -N)
  | 7 => (N, u-N)

theorem square_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N) :
    ∃ i : Fin 8, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ squareFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (n = N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ 0 < n ∧ n ≤ N) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (n = -N ∧ 0 ≤ m ∧ m < N) ∨
      (m = N ∧ -N ≤ n ∧ n < 0) := by omega
  rcases faces with h | h | h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, N-n, by omega, by omega, ?_⟩
    change (-N, N-(N-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨6, m, by omega, by omega, ?_⟩
    change (m, -N) = (m,n)
    congr 1
    omega
  · refine ⟨7, n+N, by omega, by omega, ?_⟩
    change (N, n+N-N) = (m,n)
    congr 1 <;> omega

def hexFace (N u : ℤ) : Fin 6 → ℤ × ℤ
  | 0 => (N, u)
  | 1 => (N-u, N)
  | 2 => (-u, N-u)
  | 3 => (-N, -u)
  | 4 => (u-N, -N)
  | 5 => (u, u-N)

theorem hex_shell_cover (N m n : ℤ) (hN : 0 < N)
    (hm : -N ≤ m ∧ m ≤ N) (hn : -N ≤ n ∧ n ≤ N)
    (hmn : -N ≤ m - n ∧ m - n ≤ N)
    (boundary : m = N ∨ n = N ∨ m = -N ∨ n = -N ∨ m - n = N ∨ m - n = -N) :
    ∃ i : Fin 6, ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ hexFace N u i = (m,n) := by
  have faces : (m = N ∧ 0 ≤ n ∧ n < N) ∨
      (n = N ∧ 0 < m ∧ m ≤ N) ∨
      (m-n = -N ∧ -N < m ∧ m ≤ 0) ∨
      (m = -N ∧ -N < n ∧ n ≤ 0) ∨
      (n = -N ∧ -N ≤ m ∧ m < 0) ∨
      (m-n = N ∧ 0 ≤ m ∧ m < N) := by omega
  rcases faces with h | h | h | h | h | h
  · refine ⟨0, n, by omega, by omega, ?_⟩
    change (N, n) = (m,n)
    congr 1
    omega
  · refine ⟨1, N-m, by omega, by omega, ?_⟩
    change (N-(N-m), N) = (m,n)
    congr 1 <;> omega
  · refine ⟨2, -m, by omega, by omega, ?_⟩
    change (-(-m), N-(-m)) = (m,n)
    congr 1 <;> omega
  · refine ⟨3, -n, by omega, by omega, ?_⟩
    change (-N, -(-n)) = (m,n)
    congr 1 <;> omega
  · refine ⟨4, m+N, by omega, by omega, ?_⟩
    change (m+N-N, -N) = (m,n)
    congr 1 <;> omega
  · refine ⟨5, m, by omega, by omega, ?_⟩
    change (m, m-N) = (m,n)
    congr 1
    omega

end GammaSigmaOrbit

namespace GammaMeasure
open CM

/-- Center a point by subtracting the nearest integer in each period coordinate. -/
theorem exists_centered_period (L : PeriodPair) (z : ℂ) :
    ∃ a b : ℝ, ∃ s ∈ L.lattice, |a| ≤ 1/2 ∧ |b| ≤ 1/2 ∧
      z = (a * L.ω₁ + b * L.ω₂) + s := by
  let x := L.basis.repr z 0
  let y := L.basis.repr z 1
  refine ⟨x - round x, y - round y, (round x : ℂ)*L.ω₁ + (round y : ℂ)*L.ω₂,
    PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩, abs_sub_round x, abs_sub_round y, ?_⟩
  have h := L.basis.sum_repr z
  rw [Fin.sum_univ_two, PeriodPair.basis_zero, PeriodPair.basis_one] at h
  change (x : ℂ)*L.ω₁ + (y : ℂ)*L.ω₂ = z at h
  push_cast
  linear_combination -h

def sigmaGaussian (hex : Bool) : ℝ :=
  Real.pi / (2 * latticeSpacing hex * chartOmega hex ^ 2)

theorem chart_eta_conj (hex : Bool) {s : ℂ} (hs : s ∈ (chartPeriods hex).lattice) :
    eta (chartPeriods hex) s = (2 * sigmaGaussian hex : ℝ) * (starRingEnd ℂ) s := by
  cases hex
  · change eta lemniscatic s = _
    rw [cmLem.eta_eq_conj hs, eta_varpi, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, lemniscatic]
    field_simp [varpi_ne_zero']
  · change eta equianharmonic s = _
    rw [cmRho.eta_eq_conj hs, eta_omegaRho, map_div₀]
    simp [sigmaGaussian, latticeSpacing, chartOmega, equianharmonic, etaRho, r3]
    field_simp [omegaRho_ne_zero', Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 3)]

/-- The Gaussian normalization removes the multiplier of every lattice translation. -/
theorem chart_sigma_translate (hex : Bool) (z : ℂ) {s : ℂ}
    (hs : s ∈ (chartPeriods hex).lattice) :
    ‖sigma (chartPeriods hex) (z+s)‖ * Real.exp (-sigmaGaussian hex * ‖z+s‖^2) =
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) := by
  rw [sigma_add _ hs, norm_mul, norm_mul, Complex.norm_exp,
    show ‖sigmaSign (chartPeriods hex) s‖ = 1 by unfold sigmaSign; split <;> simp, one_mul,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, chart_eta_conj hex hs]
  congr 2
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- An infinite product for a rotated elementary factor has the original sigma product as limit. -/
private theorem rotated_factor (L : PeriodPair) {c : ℂ} (hc : LSG.CM.IsLatUnit L c) (z : ℂ) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) (sigmaProd L z) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd L).hasProd (Set.mem_univ z)
  have g := (LSG.CM.latEquiv L hc).symm.hasProd_iff.mpr h
  convert g using 1
  funext l
  change weierstrassFactor _ = weierstrassFactor (z / (c⁻¹ * (l : ℂ)))
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private theorem neg_factor {L : PeriodPair} {c : ℂ} {P : ℂ} {z : ℂ}
    (h : HasProd (fun l : L.lattice ↦ weierstrassFactor (c * (z / l))) P) :
    HasProd (fun l : L.lattice ↦ weierstrassFactor (-(c * (z / l)))) P := by
  simpa [Function.comp_def, div_neg] using (Equiv.neg L.lattice).hasProd_iff.mpr h

/-- All lattice points can be kept in the index set by taking the fourth power. -/
theorem square_rotated_product (z : ℂ) :
    HasProd (fun l : lemniscatic.lattice ↦ 1 - (z / (l : ℂ)) ^ 4)
      (sigmaProd lemniscatic z ^ 4) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd lemniscatic).hasProd (Set.mem_univ z)
  have hn := (Equiv.neg lemniscatic.lattice).hasProd_iff.mpr h
  have hi := rotated_factor _ cmLem.unit z
  have hn' : HasProd (fun l : lemniscatic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd lemniscatic z) := by simpa [Function.comp_def, div_neg] using hn
  rw [show sigmaProd lemniscatic z ^ 4 = (sigmaProd lemniscatic z ^ 2)^2 by ring]
  simpa only [GammaSigmaOrbit.square_orbit, ← pow_two] using
    (h.mul hn').mul (hi.mul (neg_factor hi))

/-- The corresponding identity for the hexagonal lattice involves all six rotations. -/
theorem hex_rotated_product (z : ℂ) :
    HasProd (fun l : equianharmonic.lattice ↦ 1 - (z / (l : ℂ)) ^ 6)
      (sigmaProd equianharmonic z ^ 6) := by
  have h := (hasProdLocallyUniformlyOn_sigmaProd equianharmonic).hasProd (Set.mem_univ z)
  have hn' : HasProd (fun l : equianharmonic.lattice ↦ weierstrassFactor (-(z / l)))
      (sigmaProd equianharmonic z) := by
    simpa [Function.comp_def, div_neg] using (Equiv.neg equianharmonic.lattice).hasProd_iff.mpr h
  have hr := rotated_factor _ cmRho.unit z
  have hr₂ : LSG.CM.IsLatUnit equianharmonic (rho^2) := by
    refine ⟨pow_ne_zero _ rho_ne_zero, ?_, ?_⟩
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.mul_mem _ (cmRho.unit.mul_mem _ hx)
    · intro x hx
      simpa [sq, mul_assoc] using cmRho.unit.inv_mul_mem _ (cmRho.unit.inv_mul_mem _ hx)
  have h₂ := rotated_factor _ hr₂ z
  have v := ((h.mul hn').mul (hr.mul (neg_factor hr))).mul (h₂.mul (neg_factor h₂))
  have cyc : rho^2+rho+1=0 := by rw [rho_sq]; ring
  convert v using 1
  · funext l
    exact (GammaSigmaOrbit.hex_orbit _ _ cyc).symm
  · ring
end GammaMeasure

namespace GammaMeasure
open CM Finset
open scoped BigOperators

private def latticePoint (L : PeriodPair) (mn : ℤ × ℤ) : L.lattice :=
  ⟨mn.1 * L.ω₁ + mn.2 * L.ω₂, PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩⟩

private def coords {L : PeriodPair} (l : L.lattice) : ℤ × ℤ :=
  (L.latticeBasis.repr l 0, L.latticeBasis.repr l 1)

private theorem coords_spec {L : PeriodPair} (l : L.lattice) : latticePoint L (coords l) = l := by
  apply Subtype.ext
  have h := L.latticeBasis.sum_repr l
  rw [Fin.sum_univ_two] at h
  simpa [latticePoint, coords, zsmul_eq_mul] using congrArg (fun v : L.lattice ↦ (v : ℂ)) h

private def radius (hex : Bool) (mn : ℤ × ℤ) : ℕ :=
  max (max mn.1.natAbs mn.2.natAbs) (if hex then (mn.1-mn.2).natAbs else 0)

private theorem radius_zero {hex : Bool} {L : PeriodPair} {l : L.lattice}
    (h : radius hex (coords l) = 0) : (l : ℂ) = 0 := by
  obtain ⟨hm, hn⟩ : (coords l).1 = 0 ∧ (coords l).2 = 0 := by
    have z : max (coords l).1.natAbs (coords l).2.natAbs ≤ 0 :=
      (le_max_left _ _).trans (Nat.le_of_eq h)
    simpa using z
  rw [← coords_spec l]
  simp [latticePoint, hm, hn]

private theorem face_cover (hex : Bool) (m n : ℤ) {N : ℕ}
    (eqN : radius hex (m, n) = N) (hN : 0 < N) :
    ∃ i : Fin (if hex then 6 else 8), ∃ u : ℕ, u < N ∧
      (if h : hex then GammaSigmaOrbit.hexFace N u (Fin.cast (by simp [h]) i)
        else GammaSigmaOrbit.squareFace N u (Fin.cast (by simp [h]) i)) = (m,n) := by
  have h := congrArg (fun j : ℕ ↦ (j : ℤ)) eqN
  cases hex
  · have eqMax : max |m| |n| = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.square_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩
  · have eqMax : max |m| (max |n| |m-n|) = (N : ℤ) := by simpa [radius] using h
    obtain ⟨i,u,hu,hu',he⟩ := GammaSigmaOrbit.hex_shell_cover N m n (by omega)
      (by rw [← eqMax]; grind [abs_le]) (by rw [← eqMax]; grind [abs_le])
      (by rw [← eqMax]; grind [abs_le])
      (by simp [abs, max_def] at eqMax; split_ifs at eqMax <;> omega)
    exact ⟨i,u.toNat,by omega,by simpa [Int.toNat_of_nonneg hu] using he⟩

private theorem shell_card (hex : Bool) (L : PeriodPair) (S : Finset L.lattice)
    {N : ℕ} (hN : 0 < N) :
    (S.filter (fun l ↦ radius hex (coords l) = N)).card ≤ (if hex then 6 else 8) * N := by
  classical
  let face (v : Fin (if hex then 6 else 8) × Fin N) : L.lattice := latticePoint L
    (if h : hex then GammaSigmaOrbit.hexFace N v.2 (Fin.cast (by simp [h]) v.1)
      else GammaSigmaOrbit.squareFace N v.2 (Fin.cast (by simp [h]) v.1))
  have covers : Set.SurjOn face (Finset.univ : Finset (Fin (if hex then 6 else 8) × Fin N))
      (↑(S.filter (fun l ↦ radius hex (coords l) = N))) := by
    intro l hl
    have eqN := (Finset.mem_filter.mp hl).2
    obtain ⟨i,u,hu,he⟩ := face_cover hex (coords l).1 (coords l).2 eqN hN
    refine ⟨(i, ⟨u, hu⟩), Finset.mem_univ _, ?_⟩
    exact (congrArg (latticePoint L) he).trans (coords_spec l)
  simpa using Finset.card_le_card_of_surjOn face covers

/-- Sum a shellwise majorant on an arbitrary finite set of lattice points. -/
private theorem shells_sum {L : PeriodPair} (hex : Bool) (S : Finset L.lattice)
    (f : L.lattice → ℝ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hzero : ∀ l : L.lattice, (l : ℂ) = 0 → f l = 0)
    (hbound : ∀ l i, radius hex (coords l) = i+1 → f l ≤ w i) :
    ∑ l ∈ S, f l ≤ ∑ i ∈ range (S.sup fun l ↦ radius hex (coords l)),
      ((if hex then 6 else 8 : ℕ) * (i+1) : ℕ) * w i := by
  classical
  let rad (l : L.lattice) := radius hex (coords l)
  let K := S.sup rad
  have h := sum_fiberwise_of_maps_to (t := range (K+1)) (g := rad)
    (fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hl))) f
  rw [← h, sum_range_succ', show (∑ l ∈ S with rad l = 0, f l) = 0 from
    sum_eq_zero fun l hl ↦ hzero l (radius_zero (mem_filter.mp hl).2), add_zero]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _l ∈ S.filter (fun l ↦ rad l = i+1), w i :=
      sum_le_sum fun l hl ↦ hbound l i (mem_filter.mp hl).2
    _ = ((S.filter (fun l ↦ rad l = i+1)).card : ℝ) * w i := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card hex L S (Nat.succ_pos i))
      (hw i)
end GammaMeasure

namespace GammaMeasure
open CM Finset

private theorem length_formula (hex : Bool) (a b : ℝ) :
    ‖(a : ℂ)*(chartPeriods hex).ω₁ + (b : ℂ)*(chartPeriods hex).ω₂‖^2 =
      (chartOmega hex)^2 * (if hex then a^2-a*b+b^2 else a^2+b^2) := by
  cases hex <;> simp [Complex.sq_norm, Complex.normSq_apply, chartPeriods, chartOmega,
    lemniscatic, equianharmonic, rho, r3, Complex.mul_re, Complex.mul_im] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private theorem radial_lower (hex : Bool) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    (chartOmega hex)^2 * ((i : ℝ)+1)^2 ≤ (if hex then 4/3 else 1 : ℝ) * ‖(l : ℂ)‖^2 := by
  let m := (coords l).1
  let n := (coords l).2
  have v : (l : ℂ) = (m:ℂ)*(chartPeriods hex).ω₁ + (n:ℂ)*(chartPeriods hex).ω₂ :=
    (congrArg (fun t : (chartPeriods hex).lattice ↦ (t:ℂ)) (coords_spec l)).symm
  have v' := length_formula hex (m:ℝ) (n:ℝ)
  push_cast at v'
  rw [v, v', mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e := congrArg (fun j : ℕ ↦ (j:ℝ)) hi
  change ((max (max m.natAbs n.natAbs) (if hex then (m-n).natAbs else 0) : ℕ):ℝ) = _ at e
  cases hex
  · have eqMax : max |(m:ℝ)| |(n:ℝ)| = i+1 := by simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [max_def]; split <;> rw [sq_abs] <;> nlinarith [sq_nonneg (m:ℝ), sq_nonneg (n:ℝ)]
  · have eqMax : max |(m:ℝ)| (max |(n:ℝ)| |(m:ℝ)-n|) = i+1 := by
      simpa [Nat.cast_natAbs] using e
    rw [← eqMax]
    simp only [↓reduceIte]
    have h := GammaSigmaOrbit.hex_squared_length (m:ℝ) (n:ℝ)
    simp only [max_def]
    split_ifs <;> rw [sq_abs] <;> linarith [h.1, h.2.1, h.2.2]

private theorem ratio_sq (hex : Bool) (z : ℂ) (l : (chartPeriods hex).lattice) (i : ℕ)
    (hi : radius hex (coords l) = i + 1) :
    ‖z / l‖^2 ≤ (if hex then 4/3 else 1 : ℝ) * (‖z‖ / chartOmega hex)^2 / ((i:ℝ)+1)^2 := by
  have low := radial_lower hex l i hi
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have hK : 0 < (if hex then 4/3 else 1 : ℝ) := by split <;> norm_num
  have pos : 0 < ‖(l : ℂ)‖^2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) low) hK.le
  rw [norm_div, div_pow, div_pow, div_le_div_iff₀ pos (by positivity),
    mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = ‖z‖^2 * ((chartOmega hex)^2 * ((i:ℝ)+1)^2) := by ring
    _ ≤ ‖z‖^2 * ((if hex then 4/3 else 1 : ℝ) * ‖(l:ℂ)‖^2) :=
      mul_le_mul_of_nonneg_left low (sq_nonneg _)
    _ = _ := by ring
end GammaMeasure

namespace GammaMeasure
open CM Finset GammaSigmaOrbit

private theorem finite_square (S : Finset lemniscatic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^4 ≤ 12 * (‖z‖ / chartOmega false)^4 := by
  let r := ‖z‖ / chartOmega false
  let K := S.sup fun l ↦ radius false (coords l)
  let w (i : ℕ) := r^4 / ((i:ℝ)+1)^4
  have h := shells_sum false S (fun l ↦ ‖z/(l:ℂ)‖^4) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq false z l i hi
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at low
      have up := pow_le_pow_left₀ (sq_nonneg _) low 2
      simpa [w, r, div_pow, ← pow_mul] using up)
  apply h.trans
  change (∑ i ∈ range K, ((8 * (i+1) : ℕ) : ℝ) * w i) ≤ 12*r^4
  have cost (i : ℕ) : ((8*(i+1):ℕ):ℝ) * w i = (8*r^4)*(1/((i:ℝ)+1)^3) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₃ := (radial_shell_budgets K).1
  rw [sum_range_succ] at h₃
  have hpos : 0 ≤ 1/((K:ℝ)+1)^3 := by positivity
  have hpos' : 0 ≤ 1/(2*((K:ℝ)+1)^2) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 8*r^4 by positivity)
    (show 0 ≤ 3/2 - ∑ i ∈ range K, 1/((i:ℝ)+1)^3 by linarith)]

private theorem finite_hex (S : Finset equianharmonic.lattice) (z : ℂ) :
    ∑ l ∈ S, ‖z / (l:ℂ)‖^6 ≤ 6 * (64/27 * (5/4) * (‖z‖ / chartOmega true)^6) := by
  let r := ‖z‖ / chartOmega true
  let K := S.sup fun l ↦ radius true (coords l)
  let w (i : ℕ) := (64/27)*r^6 / ((i:ℝ)+1)^6
  have h := shells_sum true S (fun l ↦ ‖z/(l:ℂ)‖^6) w (fun _ ↦ by dsimp [w]; positivity)
    (by intro l hl; simp [hl]) (by
      intro l i hi
      have low := ratio_sq true z l i hi
      have up := pow_le_pow_left₀ (sq_nonneg _) low 3
      change _ ≤ ((4/3:ℝ)*r^2/((i:ℝ)+1)^2)^3 at up
      norm_num [w, div_pow, mul_pow, ← pow_mul] at up ⊢
      exact up)
  apply h.trans
  change (∑ i ∈ range K, ((6 * (i+1) : ℕ) : ℝ) * w i) ≤ 6*(64/27*(5/4)*r^6)
  have cost (i : ℕ) : ((6*(i+1):ℕ):ℝ) * w i = (6*(64/27)*r^6)*(1/((i:ℝ)+1)^5) := by
    dsimp [w]; push_cast; field_simp
  simp_rw [cost]
  rw [← mul_sum]
  have h₅ := (radial_shell_budgets K).2
  rw [sum_range_succ] at h₅
  have hpos : 0 ≤ 1/((K:ℝ)+1)^5 := by positivity
  have hpos' : 0 ≤ 1/(4*((K:ℝ)+1)^4) := by positivity
  nlinarith only [mul_nonneg (show 0 ≤ 6*(64/27:ℝ)*r^6 by positivity)
    (show 0 ≤ 5/4 - ∑ i ∈ range K, 1/((i:ℝ)+1)^5 by linarith)]

private theorem prod_limit {L : PeriodPair} {z : ℂ} {d : ℕ} {B : ℝ} (hd : 0 < d)
    (hp : HasProd (fun l : L.lattice ↦ 1 - (z / (l:ℂ))^d) (sigmaProd L z ^ d))
    (bound : ∀ S : Finset L.lattice, ∑ l ∈ S, ‖z / (l:ℂ)‖^d ≤ d * B) :
    ‖sigmaProd L z‖ ≤ Real.exp B := by
  have top : ‖sigmaProd L z ^ d‖ ≤ Real.exp ((d:ℝ)*B) :=
    le_of_tendsto' hp.norm fun S ↦ by
      simpa only [norm_prod] using (orbit_product_le S _ d).trans (Real.exp_le_exp.mpr (bound S))
  rw [norm_pow, Real.exp_natCast_mul] at top
  exact le_of_not_gt fun bad ↦ (pow_lt_pow_left₀ bad (Real.exp_pos _).le hd.ne').not_ge top

private theorem chart_sigma_centered (hex : Bool) (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    let z := (a : ℂ)*(chartPeriods hex).ω₁ + (b:ℂ)*(chartPeriods hex).ω₂
    ‖sigma (chartPeriods hex) z‖ * Real.exp (-sigmaGaussian hex * ‖z‖^2) ≤ chartOmega hex := by
  intro z
  let r := ‖z‖ / chartOmega hex
  have hw : 0 < chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have form : r^2 = (if hex then a^2-a*b+b^2 else a^2+b^2) := by
    dsimp only [r, z]; rw [div_pow, length_formula, mul_div_cancel_left₀ _ (pow_ne_zero _ hw.ne')]
  have aa := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have bb := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ab : -(a*b) ≤ 1/4 := by
    have := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
    rw [← abs_mul] at this
    linarith [neg_le_abs (a*b)]
  have localR : r^2 ≤ (if hex then 3/4 else 1/2 : ℝ) := by
    rw [form]; split <;> nlinarith
  have zr : ‖z‖ ≤ chartOmega hex := by
    have h1 : r ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
      split at localR <;> linarith
    exact (div_le_one hw).mp h1
  have bound : ‖sigmaProd (chartPeriods hex) z‖ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) := by
    cases hex
    · apply (prod_limit (by decide : 0 < 4) (square_rotated_product z)
        (B := 3*r^4) (fun S ↦ by
          change _ ≤ 4*(3*(‖z‖/chartOmega false)^4)
          linarith only [finite_square S z])).trans
      apply Real.exp_le_exp.mpr
      convert square_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
    · apply (prod_limit (by decide : 0 < 6) (hex_rotated_product z)
        (B := 64/27*(5/4)*r^6) (finite_hex · z)).trans
      apply Real.exp_le_exp.mpr
      convert hex_scalar r localR using 1
      dsimp [r, sigmaGaussian, latticeSpacing]; ring
  rw [sigma, norm_mul, mul_assoc]
  apply le_trans _ zr
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ Real.exp (sigmaGaussian hex * ‖z‖^2) * Real.exp (-sigmaGaussian hex * ‖z‖^2) :=
      mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero]

/-- Uniform growth of the canonical sigma function on both Gamma charts. -/
theorem chart_sigma_global (hex : Bool) (z : ℂ) :
    ‖sigma (chartPeriods hex) z‖ ≤ chartOmega hex * Real.exp (sigmaGaussian hex * ‖z‖^2) := by
  obtain ⟨a,b,s,hs,ha,hb,hz⟩ := exists_centered_period (chartPeriods hex) z
  have h := chart_sigma_centered hex a b ha hb
  rw [hz, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul,
    chart_sigma_translate hex _ hs]
  exact h
end GammaMeasure

namespace GammaMeasure
theorem chart_sigma_on_disk (hex : Bool) (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R + 1) :
    ‖sigma (chartPeriods hex) z‖ ≤ Real.exp (DiskCell.logSigma hex R) := by
  have hw := (chart_period_bounds hex).2
  rw [div_lt_iff₀ Real.pi_pos] at hw
  have small : chartOmega hex ≤ 8 := by linarith [Real.pi_lt_four]
  have pos : 0 ≤ sigmaGaussian hex := by
    unfold sigmaGaussian
    have := spacing_pos hex
    positivity
  apply (chart_sigma_global hex z).trans
  rw [DiskCell.logSigma, Real.exp_add, Real.exp_log (by norm_num : 0 < (8:ℝ))]
  apply mul_le_mul small _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) pos).trans_eq
  unfold sigmaGaussian
  ring
end GammaMeasure
