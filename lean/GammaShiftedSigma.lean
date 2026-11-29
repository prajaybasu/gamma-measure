module
public import GammaSigmaDuplication
public import GammaMeasure

/-! Lower bounds for the diagonal sigma factor at every interpolation node. -/
@[expose] public noncomputable section
open Complex PeriodPair LSG.Weierstrass
open scoped Real
namespace GammaMeasure.CM

theorem sigma_le_shift (L : PeriodPair) (z : ℂ) {s : ℂ} (hΛ : s ∈ L.lattice)
    (he : 0 ≤ (eta L s * (z + s / 2)).re) : ‖sigma L z‖ ≤ ‖sigma L (z + s)‖ := by
  rw [sigma_add L hΛ,norm_mul,norm_mul,Complex.norm_exp,
    show ‖sigmaSign L s‖ = 1 by unfold sigmaSign; split <;> simp,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp he)

theorem square_sigma_rows (m n : ℤ) :
    1 < ‖sigma lemniscatic (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂))‖ := by
  apply square_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_lem]
  have hK : 0 ≤ (m:ℝ)^2 + m + (n:ℝ)^2 := by exact_mod_cast GammaMeasure.square_shift m n
  have hId : (etaLem m n * (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂)/2)).re =
      Real.pi / 2 * ((m:ℝ)^2 + m + (n:ℝ)^2) := by
    simp [etaLem,lemniscatic,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    field_simp [varpi_pos.ne'] ; ring
  rw [hId]
  positivity

theorem hex_sigma_rows (m n : ℤ) :
    1 < ‖sigma equianharmonic (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂))‖ := by
  apply hex_sigma_gt_one.trans_le (sigma_le_shift _ _ (PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩) ?_)
  rw [eta_rho]
  have hK : 0 ≤ (m:ℝ)^2 - m*n + (n:ℝ)^2 + m := by exact_mod_cast GammaMeasure.hex_shift m n
  have hId : (etaR m n * (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
      Real.pi / Real.sqrt 3 * ((m:ℝ)^2 - m*n + (n:ℝ)^2 + m) := by
    have hη : etaRho = ((2*Real.pi / (Real.sqrt 3*omegaRho):ℝ):ℂ) := by
      simp [etaRho,r3]
    rw [etaR,mul_comm _ etaRho,mul_assoc,hη,Complex.re_ofReal_mul]
    have hpoly : (((m:ℂ)+n*rhoBar) * (hexNode +
        (m*equianharmonic.ω₁+n*equianharmonic.ω₂)/2)).re =
        omegaRho/2*((m:ℝ)^2-m*n+(n:ℝ)^2+m) := by
      simp [hexNode,equianharmonic,rho,rhoBar,r3,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
    rw [hpoly]
    field_simp [omegaRho_pos.ne']
  rw [hId]
  exact mul_nonneg (by positivity) hK

end GammaMeasure.CM
