module
public import GammaNodeError
public import GammaOuterGrowth
public import GammaShiftedSigma
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Entire interpolation vector and the nonvanishing Taylor diagonal on each chart. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped ContDiff

def analyticVector (L : PeriodPair) (θ : ℂ) (a b : ℕ) (z : ℂ) :
    EuclideanSpace ℂ (Fin ((a+1)*(b+1))) :=
  WithLp.toLp 2 (fun i =>
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    entireMonomial L θ a b k.1 k.2 z)

theorem analyticVector_smooth (L : PeriodPair) (θ : ℂ) (a b : ℕ) :
    ContDiff ℂ ∞ (analyticVector L θ a b) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (differentiable_entireMonomial L θ a b _ _).contDiff

theorem analyticVector_jet (L : PeriodPair) (θ z : ℂ) (a b t : ℕ)
    (i : Fin ((a + 1) * (b + 1))) :
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    (((t.factorial:ℂ)⁻¹ • iteratedDeriv t (analyticVector L θ a b) z) :
        EuclideanSpace ℂ (Fin ((a+1)*(b+1)))) i =
      coeff t (analyticJet (entireMonomial L θ a b k.1 k.2) z) := by
  intro k
  rw [coeff_analyticJet]
  exact (normalized_jet_map (EuclideanSpace.proj i) _ (analyticVector_smooth L θ a b) t z).symm

theorem analyticVector_outer (L : PeriodPair) (θ z : ℂ) (a b : ℕ) {R W : ℝ}
    (hz : ‖z‖ ≤ R) (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W)
    (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) (i : Fin ((a+1)*(b+1))) :
    ‖analyticVector L θ a b z i‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
  exact outer_monomial_bound L θ z (i := k.1) (j := k.2)
    (Nat.le_of_lt_succ k.1.isLt) (Nat.le_of_lt_succ k.2.isLt) hz hθ hW outer

theorem node_diagonal (L : PeriodPair) (z : ℂ) (V : ℂ⟦X⟧) (e t : ℕ)
    (h0 : coeff 0 V = 0) (h1 : ‖coeff 1 V‖ = 1) (sigmaLower : 1 ≤ ‖sigma L z‖) :
    1 ≤ ‖coeff t (analyticJet (sigma L) z ^ e * V ^ t)‖ := by
  rw [scaled_jet_diagonal _ _ h0, norm_mul, norm_pow,h1,one_pow,mul_one,
    coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    coeff_analyticJet]
  simpa using one_le_pow₀ sigmaLower (n := e)

theorem hex_weight_diagonal (m n : ℤ) (e t : ℕ) :
    let L := CM.equianharmonic
    let s := m*L.ω₁+n*L.ω₂
    let z := CM.hexNode+s
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * analyticJet L.weierstrassP z^t)‖ := by
  intro L s z
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  apply node_diagonal _ _ _ _ _ _ _ (CM.hex_sigma_rows m n).le
  · simp [z,L.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1,L]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      L.deriv_weierstrassP]
    rw [show z=CM.hexNode+s from rfl, L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]

theorem square_weight_diagonal (m n : ℤ) (e t : ℕ) :
    let L := CM.lemniscatic
    let s := m*L.ω₁+n*L.ω₂
    let z := L.ω₁/2+s
    let V := analyticJet (fun w => -I/4*L.derivWeierstrassP w) z
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * V^t)‖ := by
  intro L s z V
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hx : L.weierstrassP z=1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : L.derivWeierstrassP z=0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans
      CM.square_torsion.2
  apply node_diagonal _ _ _ _ _ _ _ (CM.square_sigma_rows m n).le
  · simp [V,hy]
  · change ‖coeff 1 (analyticJet _ z)‖=1
    simp only [coeff_analyticJet,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one]
    rw [((hasDerivAt_derivWeierstrassP L hz).const_mul (-I/4)).deriv,hx,CM.square_invariants.1]
    norm_num [norm_mul,norm_div]

end GammaMeasure
