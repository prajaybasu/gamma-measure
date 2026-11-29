module

public import GammaPrimitive
public import GammaInvariantFactor
public import Mathlib.RingTheory.Localization.FractionRing

/-! The quotient rule connects elliptic analytic evaluations with the
common-factor criterion over the actual fraction field of a coefficient ring. -/

@[expose] public section
namespace GammaMeasure
open scoped Differential Topology
open Filter Set Polynomial

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Differential R] [Differential K] [DifferentialAlgebra R K]

/-- Evaluation of integral coefficients suffices. A denominator need only be
nonzero at one regular point, which can depend on the denominator. -/
theorem elliptic_fraction_no_primitive (L : PeriodPair) (α : ℂ) (u : R)
    (ev : ℂ → R →+* ℂ)
    (regular : ∀ a z, z ∉ L.lattice → HasDerivAt (fun w ↦ ev w a) (ev z a′) z)
    (period : ∀ a ω, ω ∈ L.lattice → ∀ z ∉ L.lattice, ev (z + ω) a = ev z a)
    (detect : ∀ b : R, b ≠ 0 → ∃ z ∉ L.lattice, ev z b ≠ 0)
    (velocity : ∀ z ∉ L.lattice, ev z u = -L.weierstrassP z - α) :
    ¬ ∃ c : K, c′ = algebraMap R K u := by
  rintro ⟨c, hc⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R c
  have bn : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have bk := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr bn
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← algebraMap.coe_deriv,
    ← algebraMap.coe_deriv] at hc
  have ident : b * a′ - a * b′ = u * b^2 := by
    apply IsFractionRing.injective R K
    simp only [map_sub, map_mul, map_pow]
    field_simp [bk] at hc
    linear_combination hc
  obtain ⟨z₀, hz₀, hden⟩ := detect b bn
  have analytics (a : R) : AnalyticOnNhd ℂ (fun z ↦ ev z a) (L.lattice : Set ℂ)ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ (LSG.Weierstrass.isOpen_compl_coe_lattice L)
    exact fun z hz ↦ (regular a z hz).differentiableAt.differentiableWithinAt
  have nb := (regular b z₀ hz₀).continuousAt.eventually_ne hden
  have dom : ∀ᶠ z in 𝓝 z₀, z ∉ L.lattice :=
    (LSG.Weierstrass.isOpen_compl_coe_lattice L).mem_nhds hz₀
  have both := dom.and nb
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp both
  apply no_periodic_quotient_primitive L α _ _ (analytics a) (analytics b)
    (period a) (period b) z₀ r hr (fun z hz ↦ ball hz)
  intro z hz
  obtain ⟨off, nz⟩ := ball hz
  apply ((regular a z off).div (regular b z off) nz).congr_deriv
  rw [← velocity z off]
  apply (div_eq_iff (pow_ne_zero 2 nz)).mpr
  have eq := congrArg (ev z) ident
  simpa [mul_comm, map_sub, map_mul, map_pow] using eq

end GammaMeasure
