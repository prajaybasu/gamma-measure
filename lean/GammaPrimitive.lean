module

public import GammaPeriodOrbit

/-! The analytic obstruction to a primitive applies to a quotient even when
its denominator has zeros on the punctured plane. -/

@[expose] public section
namespace GammaMeasure
open LSG.Weierstrass Set Filter
open scoped Topology

/-- A periodic quotient cannot have the derivative of a deformed zeta leaf
on even one open ball where its denominator is nonzero. -/
theorem no_periodic_quotient_primitive (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ)
    (hB : AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ)
    (pA : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z)
    (pB : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z)
    (z₀ : ℂ) (R : ℝ) (pos : 0 < R)
    (reg : ∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) :
    ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z := by
  intro primitive
  let F := fun z ↦ zeta L z - α * z + 0
  have leaf (z) (hz : z ∉ L.lattice) : HasDerivAt F (-L.weierstrassP z - α) z :=
    zeta_leaf_derivative L α 0 z hz
  obtain ⟨c, eq⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
    (𝕜 := ℂ) (convex_ball z₀ R).isPreconnected
    (fun z hz ↦ (primitive z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (leaf z (reg z hz).1).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (primitive z hz).deriv.trans (leaf z (reg z hz).1).deriv.symm)
  have hz₀ := reg z₀ (Metric.mem_ball_self pos)
  have diffF : DifferentiableOn ℂ F (L.lattice : Set ℂ)ᶜ :=
    fun z hz ↦ (leaf z hz).differentiableAt.differentiableWithinAt
  have analyticF := diffF.analyticOnNhd (isOpen_compl_coe_lattice L)
  have eqAll : EqOn A (fun z ↦ (F z + c) * B z) (L.lattice : Set ℂ)ᶜ := by
    apply hA.eqOn_of_preconnected_of_eventuallyEq ((analyticF.add analyticOnNhd_const).mul hB)
      (isConnected_compl_lattice L).isPreconnected hz₀.1
    filter_upwards [Metric.ball_mem_nhds z₀ pos] with z hz
    exact (div_eq_iff (reg z hz).2).mp (eq hz)
  let Q := fun z ↦ Polynomial.C (B z) * Polynomial.X - Polynomial.C (A z)
  have vanish := zeta_leaf_polynomial L α c Q
    (fun ω hω z hz ↦ by simp only [Q, pA ω hω z hz, pB ω hω z hz])
    (fun z hz ↦ by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [sub_eq_zero, eqAll hz]
      simp [F, mul_comm]) z₀ hz₀.1
  have cf := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) vanish
  exact hz₀.2 (by simpa [Q] using cf)

end GammaMeasure
