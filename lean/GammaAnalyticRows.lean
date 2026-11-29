/-
Copyright (c) 2026. Upstream author: Shawn Krisman.
Released under Apache 2.0 license as described in lean/LSG/LICENSE (see NOTICE).
The logarithmic-derivative argument in sigma_times_wp follows
LSG/Weierstrass/OrderTwo.lean, e116a28c34810a802868965d00d2ae986fa627e7.
Modified in 2026 for gamma-measure: full-period normalization and row evaluations.
-/
module
public import GammaTorsionValues
@[expose] public noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology
namespace GammaMeasure

theorem sigma_times_wp (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L z ^ 2 * ℘[L] z =
      deriv (sigma L) z ^ 2 - sigma L z * deriv (deriv (sigma L)) z := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := ((differentiable_sigma L).deriv z).hasDerivAt
  have heq : zeta L =ᶠ[𝓝 z] fun w => deriv (sigma L) w / sigma L w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [deriv_sigma L hw, mul_div_cancel_right₀ _ (sigma_ne_zero L hw)]
  have h := (hasDerivAt_zeta L hz).unique ((h1.div h0 hs).congr_of_eventuallyEq heq)
  field_simp at h
  linear_combination -h

def entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) (z : ℂ) : ℂ :=
  sigma L z^(2*a+b-2*i-j) * (deriv (sigma L) z^2 - sigma L z * deriv (deriv (sigma L)) z)^i *
    ((deriv (sigma L) z-θ*z*sigma L z)/I)^j

theorem differentiable_entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) :
    Differentiable ℂ (entireMonomial L θ a b i j) := by
  unfold entireMonomial
  have h := differentiable_sigma L
  have h' := h.deriv
  have h'' := h'.deriv
  fun_prop

theorem entireMonomial_eq (L : PeriodPair) (θ : ℂ) {a b i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) {z : ℂ} (hz : z ∉ L.lattice) :
    entireMonomial L θ a b i j z =
    sigma L z^(2*a+b) * (℘[L] z)^i * ((zeta L z-θ*z)/I)^j := by
  unfold entireMonomial
  rw [← sigma_times_wp L hz, deriv_sigma L hz, ← sub_mul,
    show (zeta L z - θ*z)*sigma L z/I = sigma L z*((zeta L z-θ*z)/I) by ring]
  rw [mul_pow,mul_pow,← pow_mul]
  have hn : 2*a+b = (2*a+b-2*i-j) + 2*i + j := by omega
  conv_rhs => rw [hn,pow_add,pow_add]
  ring

namespace CM
open LSG.LemniscateIndep
/-- Translation by lattice columns leaves just the row index in the vertical coordinate. -/
theorem square_row_value (m n : ℤ) :
    let L := lemniscatic
    let z := L.ω₁/2 + (m*L.ω₁+n*L.ω₂)
    (zeta L z - (Real.pi : ℂ)/(varpi:ℂ)^2*z)/I =
      -2*(n:ℂ)*((Real.pi : ℂ)/varpi) := by
  dsimp only
  have hΛ : (m:ℂ)*lemniscatic.ω₁+n*lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  have h := eta_eq_two_mul_zeta_half lemniscatic lemniscatic.ω₁_mem_lattice
    lemniscatic.ω₁_div_two_notMem_lattice
  rw [eta_varpi] at h
  rw [zeta_add lemniscatic hΛ,eta_lem,etaLem]
  rw [show zeta lemniscatic (lemniscatic.ω₁ / 2) = ((Real.pi / varpi : ℝ):ℂ)/2 by
    linear_combination -h/2]
  simp only [lemniscatic,ofReal_div]
  field_simp [varpi_ne_zero',I_ne_zero]
  ; ring

theorem hex_zeta_node :
    3 * zeta equianharmonic hexNode = (2 + rhoBar) * etaRho := by
  have h := LSG.CM.zeta_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation,sub_eq_add_neg,zeta_add equianharmonic (neg_mem equianharmonic.ω₁_mem_lattice),
    eta_neg equianharmonic equianharmonic.ω₁_mem_lattice,eta_omegaRho,rho_inv] at h
  have H : (2 + rhoBar)*(1-rhoBar) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
  linear_combination (2 + rhoBar)*h - zeta equianharmonic hexNode * H

theorem hex_row_value (m n : ℤ) :
    let L := equianharmonic
    let z := hexNode + (m*L.ω₁+n*L.ω₂)
    (zeta L z - etaRho/(omegaRho : ℂ)*z)/I =
      -2*((n:ℂ)+1/3)*((Real.pi : ℂ)/omegaRho) := by
  dsimp only
  have hΛ : (m:ℂ)*equianharmonic.ω₁+n*equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  rw [zeta_add equianharmonic hΛ,eta_rho,etaR]
  rw [show zeta equianharmonic hexNode = (2+rhoBar)*etaRho/3 by
    linear_combination hex_zeta_node/3]
  simp only [hexNode,equianharmonic,etaRho,rho,rhoBar]
  field_simp [r3_ne_zero,omegaRho_ne_zero',I_ne_zero]
  ; ring
end CM
end GammaMeasure
