module

public import GammaCommunityInputs
public import LSG.Weierstrass.Legendre

/-! A deformed Weierstrass zeta leaf satisfies no nonzero polynomial
relation with doubly periodic coefficients on the complement of the lattice. -/

@[expose] public section
open LSG.Weierstrass
namespace GammaMeasure

theorem legendre_determinant_ne (L : PeriodPair) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  split_ifs <;> simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- An identity on the leaf forces every regular vertical specialization
of its periodic coefficient polynomial to vanish identically. -/
theorem zeta_leaf_polynomial (L : PeriodPair) (α c : ℂ) (Q : ℂ → Polynomial ℂ)
    (period : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, Q (z + ω) = Q z)
    (vanish : ∀ z ∉ L.lattice, (Q z).eval (zeta L z - α * z + c) = 0)
    (z : ℂ) (hz : z ∉ L.lattice) : Q z = 0 := by
  have orbit (ω : ℂ) (hω : ω ∈ L.lattice) (n : ℕ) :
      (Q z).eval (zeta L z - α * z + c + n * (eta L ω - α * ω)) = 0 := by
    have hn : (n : ℂ) * ω ∈ L.lattice := natCast_mul_mem L hω n
    have hη : eta L ((n : ℂ) * ω) = n * eta L ω := by
      simpa using eta_zsmul L hω (n : ℤ)
    have h := vanish _ (add_notMem_lattice L hz hn)
    rw [period _ hn z hz, zeta_add_eta L hn hz, hη] at h
    convert h using 2
    ring
  exact period_orbit_polynomial _ _ _ _ α _ _ (legendre_determinant_ne L)
    (orbit _ L.ω₁_mem_lattice) (orbit _ L.ω₂_mem_lattice)

end GammaMeasure
