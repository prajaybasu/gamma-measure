module

public import GammaLocalContact
public import LSG.Weierstrass.ZetaDef
public import Mathlib.NumberTheory.Chebyshev

/-! Interfaces for the Rosser–Schoenfeld inequality and Legendre's relation. -/

@[expose] public section
namespace GammaMeasure

/-- The real inequality used in Rosser--Schoenfeld (3.35) implies the exact
lcm-height premise of both torsion charts, including the empty lcm at zero. -/
theorem chart_lcm_of_psi
    (rs : ∀ x : ℝ, 0 < x → Chebyshev.psi x < 1.03883 * x) (n : ℕ) :
    Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883 : ℝ) * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
    exact (rs _ (by positivity)).le

/-- The actual complex leaf has the differential equation used in Lemma 2
at every point off the lattice, for every slope and additive constant. -/
theorem zeta_leaf_derivative (L : PeriodPair) (α c z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ LSG.Weierstrass.zeta L w - α * w + c)
      (-L.weierstrassP z - α) z := by
  simpa using (((LSG.Weierstrass.hasDerivAt_zeta L hz).sub
    ((hasDerivAt_id z).const_mul α)).add_const c)

/-- A nonzero Legendre determinant supplies one period whose increment
remains nonzero after subtracting any linear function. -/
theorem period_increment_ne {K : Type*} [Field K] (η₁ η₂ ω₁ ω₂ α : K)
    (h : η₁ * ω₂ - η₂ * ω₁ ≠ 0) :
    η₁ - α * ω₁ ≠ 0 ∨ η₂ - α * ω₂ ≠ 0 := by
  by_contra! hzero
  apply h
  rw [sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2]
  ring

/-- If a polynomial vanishes on the two period orbits, Legendre's
determinant rules out a nonzero specialization for every slope α. -/
theorem period_orbit_polynomial {K : Type*} [Field K] [CharZero K]
    (η₁ η₂ ω₁ ω₂ α c : K) (P : Polynomial K)
    (h : η₁ * ω₂ - η₂ * ω₁ ≠ 0)
    (h₁ : ∀ m : ℕ, P.eval (c + m * (η₁ - α * ω₁)) = 0)
    (h₂ : ∀ m : ℕ, P.eval (c + m * (η₂ - α * ω₂)) = 0) : P = 0 := by
  rcases period_increment_ne η₁ η₂ ω₁ ω₂ α h with h | h
  · exact shift_orbit_root_obstruction c _ h P h₁
  · exact shift_orbit_root_obstruction c _ h P h₂

end GammaMeasure
