module
public import GammaTorsionValues

/-! Normalize the sigma addition identity at the origin and differentiate
it to compute the sigma factor at the two torsion nodes. -/
@[expose] public noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology Real
namespace GammaMeasure
variable (L : PeriodPair)

/-- The duplication identity with the normalization σ′(0) = 1. -/
theorem sigma_double {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L (2*z) = -(℘'[L] z) * sigma L z ^ 4 := by
  obtain ⟨C, _, key⟩ := sigma_identity L hz
  have atZero := eq_of_eventuallyEq_nhdsNE (u := 0)
    (F₁ := fun u ↦ ((L.weierstrassPExcept 0 u - ℘[L] z)*u^2+1) * sigmaProd L u ^ 2)
    (F₂ := fun u ↦ C * (sigma L (u-z) * sigma L (u+z)))
    (((((continuousAt_weierstrassPExcept_zero L).sub continuousAt_const).mul
        (continuousAt_id.pow 2)).add continuousAt_const).mul
        ((differentiable_sigmaProd L).continuous.continuousAt.pow 2))
    (by have hs := continuous_sigma L; fun_prop) (by
      filter_upwards [discr_add L 0 0, self_mem_nhdsWithin] with u hu hne
      have hu' : u ∉ L.lattice := by simpa using hu
      have hn : u ≠ 0 := hne
      rw [← key u hu', weierstrassP_eq_except_zero L u, sigma_eq_mul_sigmaProd L u]
      field_simp
      ; ring)
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, zero_add, sigmaProd_zero, one_pow, mul_one, zero_sub, sigma_neg] at atZero
  have hs := differentiable_sigma L
  have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
      (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
      z := by
    have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
    convert this using 1
  have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
      (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
        sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
    have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
      (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
    have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
      (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
    exact (h1.mul h2).const_mul C
  have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
      fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact key u hu
  have := hL.unique (hR.congr_of_eventuallyEq heq)
  simp only [sub_self, zero_mul, add_zero, deriv_sigma_zero, sigma_zero,
    one_mul, mul_one] at this
  rw [two_mul]
  linear_combination (sigma L (z + z)) * atZero + (sigma L z)^2 * this

end GammaMeasure

namespace GammaMeasure.CM
open LSG.LemniscateIndep

/-- At the square half-period the exact fourth power avoids a theta-product estimate. -/
theorem square_sigma_fourth :
    sigma lemniscatic (lemniscatic.ω₁ / 2) ^ 4 = Complex.exp (Real.pi / 2) / 2 := by
  let L := lemniscatic
  let z := L.ω₁ / 2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hL := ((differentiable_sigma L (2*z)).hasDerivAt).comp z
    (h := fun w : ℂ => 2*w) ((hasDerivAt_id' z).const_mul 2)
  have hR := (hasDerivAt_derivWeierstrassP L hz).neg.mul
    (((differentiable_sigma L z).hasDerivAt).pow 4)
  have eqn : (fun u : ℂ => sigma L (2*u)) =ᶠ[𝓝 z] fun u =>
      -℘'[L] u * sigma L u ^ 4 := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact GammaMeasure.sigma_double L hu
  have h := hL.unique (hR.congr_of_eventuallyEq eqn)
  have hd : 2*z = L.ω₁ := by dsimp [z]; ring
  simp only [Pi.neg_apply,Pi.pow_apply] at h
  rw [hd, deriv_sigma_of_mem L L.ω₁_mem_lattice,
    sigmaSign_of_half_notMem L L.ω₁_div_two_notMem_lattice,
    square_torsion.1, square_torsion.2, square_invariants.1, eta_varpi] at h
  have he : (((Real.pi / varpi : ℝ) : ℂ) * (L.ω₁ / 2)) = (Real.pi : ℂ) / 2 := by
    change _ * ((varpi : ℂ) / 2) = _
    push_cast
    field_simp [varpi_ne_zero'] ; exact div_self (ofReal_ne_zero.mpr varpi_pos.ne')
  rw [he] at h
  change sigma L z ^ 4 = _
  linear_combination h / 4

theorem square_sigma_gt_one : 1 < ‖sigma lemniscatic (lemniscatic.ω₁ / 2)‖ := by
  have h := congrArg norm square_sigma_fourth
  rw [norm_pow,norm_div,Complex.norm_exp] at h
  norm_num at h
  have he := Real.add_one_le_exp (Real.pi / 2)
  have hp := Real.pi_gt_three
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 4
  norm_num at hpw
  linarith

/-- At the hexagonal third-period the duplication and translation laws determine the norm. -/
theorem hex_sigma_cube :
    ‖sigma equianharmonic hexNode‖ ^ 3 = Real.exp (Real.pi / Real.sqrt 3) := by
  let L := equianharmonic
  let w := 2 * L.ω₁ + L.ω₂
  have hw : w ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨2,1,by simp [w]⟩
  have hη : eta L w = (2 + rhoBar) * etaRho := by
    simpa [etaR,w,L] using eta_rho 2 1
  have h : 2 * hexNode = -hexNode + w := by unfold hexNode w L; ring
  have harg : eta L w * (-hexNode + w / 2) = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [hη,etaRho]
    change (2 + rhoBar) * _ * (-((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) +
      (2 * (omegaRho : ℂ) + rho * omegaRho) / 2) = _
    have hprod : (2 + rhoBar) * (2 + rho) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
    rw [ofReal_div]
    change _ = (Real.pi : ℂ) / r3
    calc
      _ = ((2+rhoBar)*(2+rho)) * ((Real.pi : ℂ) / r3) / 3 := by
        field_simp [r3_ne_zero,omegaRho_ne_zero']
        have hi := mul_inv_cancel₀ omegaRho_ne_zero'
        grind
      _ = _ := by rw [hprod]; ring
  have hd := GammaMeasure.sigma_double L hex_node_regular
  rw [h,sigma_add L hw,harg,sigma_neg] at hd
  have hn := congrArg norm hd
  have hs : ‖sigmaSign L w‖ = 1 := by unfold sigmaSign; split <;> simp
  have hp : ‖℘'[L] hexNode‖ = 1 := by rcases hex_torsion.2 with h|h <;> simp [L,h]
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_exp,Complex.ofReal_re,hs,hp,one_mul] at hn
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sigma_ne_zero L hex_node_regular))
  rw [← pow_succ]
  exact hn.symm

theorem hex_sigma_gt_one : 1 < ‖sigma equianharmonic hexNode‖ := by
  have h := hex_sigma_cube
  have hpos : 0 < Real.pi / Real.sqrt 3 := by positivity
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 3
  norm_num at hpw
  linarith [Real.one_lt_exp_iff.mpr hpos]

end GammaMeasure.CM
