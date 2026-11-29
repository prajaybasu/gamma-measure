module
public import GammaSquareJets
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Jet matrices and the outer disk

At each node substitution and multiplication by a unit preserve the kernel
on truncated series. Applying this to linear combinations of the rows proves
the rank identity. The outer bound uses Cauchy on the disk enlarged by one
and the entire expressions for the two pole-cleared coordinates.
-/

@[expose] public section
open PowerSeries Finset
namespace GammaMeasure

/-- The actual ranks of the two truncated jet matrices agree at every
depth, even when the local change of parameter varies across nodes. -/
theorem translated_jet_rank {K ι κ : Type*} [Field K] [Finite ι] [Finite κ]
    (F : κ → ι → K⟦X⟧) (S V : κ → K⟦X⟧) (T : ℕ)
    (vz : ∀ k, coeff 0 (V k) = 0) (v1 : ∀ k, coeff 1 (V k) ≠ 0)
    (s0 : ∀ k, coeff 0 (S k) ≠ 0) :
    (Matrix.of fun (n : κ × Fin T) i ↦
        coeff n.2 (S n.1 * subst (V n.1) (F n.1 i))).rank =
      (Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (F n.1 i)).rank := by
  classical
  let := Fintype.ofFinite ι
  classical
  let A := Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (S n.1 * subst (V n.1) (F n.1 i))
  let B := Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (F n.1 i)
  have kernels : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext c
    let G (k : κ) := ∑ i, C (c i) * F k i
    have ag (k : κ) (n : Fin T) :
        (A.mulVecLin c) (k,n) = coeff n (S k * subst (V k) (G k)) := by
      have hv := HasSubst.of_constantCoeff_zero' (show constantCoeff (V k) = 0 by
        simpa only [coeff_zero_eq_constantCoeff] using vz k)
      dsimp only [G]
      rw [← coe_substAlgHom hv,map_sum,mul_sum,map_sum]
      change (∑ i, coeff n (S k * subst (V k) (F k i)) * c i) = _
      apply sum_congr rfl; intro i _
      rw [map_mul (substAlgHom hv),show (substAlgHom hv) (C (c i)) = C (c i) from (substAlgHom
          hv).commutes _,
        coe_substAlgHom,mul_left_comm,coeff_C_mul,mul_comm]
    have bg (k : κ) (n : Fin T) : (B.mulVecLin c) (k,n) = coeff n (G k) := by
      change (∑ i, coeff n (F k i) * c i) = coeff n (∑ i, C (c i) * F k i)
      rw [map_sum]
      apply sum_congr rfl; intro i _
      rw [coeff_C_mul,mul_comm]
    simp only [LinearMap.mem_ker]
    constructor
    · intro h; funext n
      rw [show n=(n.1,n.2) by rfl,bg]
      apply (scaled_jet_kernel _ _ _ (vz n.1) (v1 n.1) (s0 n.1) T).mp _ n.2 n.2.isLt
      intro l hl
      exact (ag n.1 ⟨l,hl⟩).symm.trans (congrFun h (n.1,⟨l,hl⟩))
    · intro h; funext n
      rw [show n=(n.1,n.2) by rfl,ag]
      apply (scaled_jet_kernel _ _ _ (vz n.1) (v1 n.1) (s0 n.1) T).mpr _ n.2 n.2.isLt
      intro l hl
      exact (bg n.1 ⟨l,hl⟩).symm.trans (congrFun h (n.1,⟨l,hl⟩))
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := B.mulVecLin.finrank_range_add_finrank_ker
  rw [kernels] at a
  change A.rank = B.rank
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  omega
/-- Bound an entire monomial after clearing the poles of the Weierstrass
functions. At a lattice point the same bound applies to the entire extension. -/
theorem sigma_monomial_bound (σ σ₁ σ₂ θ z : ℂ) (W R : ℝ) (hW : 1 ≤ W) (hR : 0 ≤ R)
    (hσ : ‖σ‖ ≤ W) (h₁ : ‖σ₁‖ ≤ W) (h₂ : ‖σ₂‖ ≤ 2 * W) (hθ : ‖θ‖ ≤ 2) (hz : ‖z‖ ≤ R)
    (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖σ^(2*a+b-2*i-j)*(σ₁^2-σ*σ₂)^i*((σ₁-θ*z*σ)/Complex.I)^j‖ ≤
      W^(2*a+b)*3^a*(1+2*R)^b := by
  have wpos := zero_le_one.trans hW
  have u : ‖σ₁^2-σ*σ₂‖ ≤ 3*W^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_mul]
    have hu := mul_le_mul hσ h₂ (norm_nonneg _) wpos
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2]
  have v : ‖(σ₁-θ*z*σ)/Complex.I‖ ≤ (1+2*R)*W := by
    rw [norm_div,Complex.norm_I,div_one]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    have pr := mul_le_mul (mul_le_mul hθ hz (norm_nonneg _) (by norm_num)) hσ
      (norm_nonneg _) (by positivity)
    linarith
  simp only [norm_mul,norm_pow]
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hσ _)
    (pow_le_pow_left₀ (norm_nonneg _) u i) (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) v j) (by positivity) (by positivity)).trans
  rw [mul_pow,mul_pow,← pow_mul]
  have ep : 2*a+b-2*i-j+2*i+j=2*a+b := by omega
  calc
    _ = W^(2*a+b-2*i-j+2*i+j)*3^i*(1+2*R)^j := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by rw [ep]; gcongr <;> linarith

/-- Cauchy's estimate supplies both sigma derivative bounds on the smaller
disk from a single supremum on the disk enlarged by one. -/
theorem sigma_outer_bound (f : ℂ → ℂ) (θ : ℂ) (W R : ℝ) (hW : 1 ≤ W)
    (hR : 0 ≤ R) (hθ : ‖θ‖ ≤ 2) (analytic : Differentiable ℂ f)
    (bound : ∀ w : ℂ, ‖w‖ ≤ R+1 → ‖f w‖ ≤ W) (z : ℂ) (hz : ‖z‖ ≤ R)
    (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖(f z)^(2*a+b-2*i-j)*((deriv f z)^2-f z*iteratedDeriv 2 f z)^i*
       (((deriv f z)-θ*z*f z)/Complex.I)^j‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  have h (n : ℕ) := normalized_jet_at_node n analytic.diffContOnCl
    (show ‖z‖ + 1 ≤ R + 1 by linarith) bound
  apply sigma_monomial_bound _ _ _ _ _ _ _ hW hR (bound z (by linarith)) _ _ hθ hz a b i j hi hj
  · simpa using h 1
  · have h₂ := h 2
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)] at h₂
    norm_num [Nat.factorial] at h₂
    linarith

end GammaMeasure
