module

public import GammaCMPeriods
public import GammaHexPeriod

/-! The Gamma-normalized curves and the values at the torsion nodes
used to define the two local jet matrices. -/
@[expose] public noncomputable section
open Complex PeriodPair LSG.Weierstrass LSG.LemniscateIndep
open scoped Real

namespace GammaMeasure.CM

theorem square_invariants : lemniscatic.g₂ = 4 ∧ lemniscatic.g₃ = 0 :=
  ⟨g₂_eq_four_of _ rfl rfl, g₃_eq_zero_of _ rfl rfl⟩

theorem square_torsion :
    lemniscatic.weierstrassP (lemniscatic.ω₁ / 2) = 1 ∧
    lemniscatic.derivWeierstrassP (lemniscatic.ω₁ / 2) = 0 := by
  let S : Sq lemniscatic varpi := ⟨varpi_pos, rfl, rfl⟩
  constructor
  · rw [S.half_eq, S.P_ofReal, S.rP_half_eq, div_self varpi_ne_zero]
    norm_num
  · exact (derivWeierstrassP_eq_zero_iff _ lemniscatic.ω₁_div_two_notMem_lattice).2
      (by rw [show 2 * (lemniscatic.ω₁ / 2) = lemniscatic.ω₁ by
        ring]; exact lemniscatic.ω₁_mem_lattice)

/-- The DLMF generators are ω and (1+ρ)ω. -/
def hexHalf : HexPeriod.HalfPeriods where
  ω₁ := (omegaRho : ℂ) / 2
  ω₃ := (1 + rho) * ((omegaRho : ℂ) / 2)
  ω₁_ne_zero := div_ne_zero omegaRho_ne_zero' two_ne_zero
  im_div_pos := by
    rw [mul_div_cancel_right₀ _ (div_ne_zero omegaRho_ne_zero' two_ne_zero)]
    simp [rho,r3]

theorem hex_shape : hexHalf.IsEquianharmonic := by
  refine ⟨by simp [hexHalf], by simpa [hexHalf] using half_pos omegaRho_pos, ?_⟩
  change (1 + rho) * _ = _ * _
  rw [HexPeriod.HalfPeriods.exp_pi_I_div_three_eq]
  simp only [rho,r3,hexHalf]
  ring

theorem hex_lattice : hexHalf.periodPair.lattice = equianharmonic.lattice := by
  ext z
  rw [hexHalf.mem_lattice_iff, PeriodPair.mem_lattice]
  change (∃ m n : ℤ, z = 2 * m * ((omegaRho : ℂ) / 2) +
      2 * n * ((1 + rho) * ((omegaRho : ℂ) / 2))) ↔
    ∃ m n : ℤ, m * (omegaRho : ℂ) + n * (rho * omegaRho) = z
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨m+n,n,by push_cast; ring⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨m-n,n,by push_cast; ring⟩

theorem hex_invariants : equianharmonic.g₂ = 0 ∧ equianharmonic.g₃ = 1 := by
  have hG (n : ℕ) : hexHalf.periodPair.G n = equianharmonic.G n := by
    unfold PeriodPair.G
    rw [hex_lattice]
  obtain ⟨h₂,h₃⟩ := hex_shape.invariants
  change 60 * hexHalf.periodPair.G 4 = 0 at h₂
  change 140 * hexHalf.periodPair.G 6 = _ at h₃
  rw [hG] at h₂ h₃
  refine ⟨h₂, h₃.trans ?_⟩
  change _ / (4 * (Real.pi : ℂ) * ((omegaRho : ℂ) / 2)) ^ 6 = 1
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ := ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/3)).ne'
  simp only [omegaRho,ofReal_div,ofReal_mul,ofReal_pow,ofReal_ofNat]
  field_simp
  ; ring

def hexNode : ℂ := (2 * equianharmonic.ω₁ + equianharmonic.ω₂) / 3

theorem hex_rotation : rho * hexNode = hexNode - equianharmonic.ω₁ := by
  change rho * ((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) = _
  unfold hexNode equianharmonic
  linear_combination (omegaRho : ℂ) / 3 * rho_sq

theorem hex_node_regular : hexNode ∉ equianharmonic.lattice := by
  intro hm
  have h : ((2 / 3 : ℚ) : ℂ) * equianharmonic.ω₁ +
      ((1 / 3 : ℚ) : ℂ) * equianharmonic.ω₂ ∈ equianharmonic.lattice := by
    convert hm using 1 ; unfold hexNode ; push_cast ; ring
  have := equianharmonic.mul_ω₁_add_mul_ω₂_mem_lattice.mp h
  norm_num at this

theorem hex_torsion :
    equianharmonic.weierstrassP hexNode = 0 ∧
    (equianharmonic.derivWeierstrassP hexNode = I ∨
     equianharmonic.derivWeierstrassP hexNode = -I) := by
  have h := LSG.CM.weierstrassP_mul equianharmonic cmRho.unit hexNode
  rw [hex_rotation, sub_eq_add_neg, equianharmonic.weierstrassP_add_coe hexNode
    ⟨-equianharmonic.ω₁, neg_mem equianharmonic.ω₁_mem_lattice⟩] at h
  have hn : rho ^ 2 ≠ 1 := by
    intro he
    have hr : rho = -2 := by linear_combination rho_sq - he
    rw [hr] at he
    norm_num at he
  have hz : equianharmonic.weierstrassP hexNode = 0 := by
    field_simp [rho_ne_zero] at h
    apply (mul_eq_zero.mp (show (rho ^ 2 - 1) * equianharmonic.weierstrassP hexNode = 0 by
      linear_combination h)).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨hz, ?_⟩
  have he := equianharmonic.derivWeierstrassP_sq hexNode hex_node_regular
  rw [hz, hex_invariants.2] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [I_sq] using he :
    equianharmonic.derivWeierstrassP hexNode ^ 2 = I ^ 2))

end GammaMeasure.CM
