module
public import GammaPlaceHeight
public import Mathlib.LinearAlgebra.Vandermonde

/-! Splitting the three roots closest to the evaluation point in the Díaz inequality. -/
@[expose] public section
namespace GammaMeasure
open Finset Matrix

/-- The determinant contribution of the remaining roots, with no root separation hypothesis. -/
theorem diaz_vandermonde_tail {n : ℕ} (v : Fin n → ℂ) :
    ‖(vandermonde v).det‖ ≤ (Real.sqrt n) ^ n * ∏ j, (max 1 ‖v j‖) ^ (n - 1) := by
  rw [← Matrix.det_transpose]
  apply hadamard_det_norm_le
  · intro j
    positivity
  · intro i j
    rw [transpose_apply, vandermonde_apply, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) (by omega : i.val ≤ n - 1))

/-- The factors incident to one of the three nearest roots use six powers of the
nearest distance. The tail products include multiplicities. -/
theorem diaz_three_distances {n : ℕ} (x z₁ z₂ z₃ : ℂ) (v : Fin n → ℂ)
    (h₁₂ : ‖x - z₁‖ ≤ ‖x - z₂‖) (h₂₃ : ‖x - z₂‖ ≤ ‖x - z₃‖)
    (hv : ∀ j, ‖x - z₃‖ ≤ ‖x - v j‖) :
    ‖x - z₁‖ ^ 6 * (‖z₂ - z₁‖ * ‖z₃ - z₁‖ * ‖z₃ - z₂‖ *
      ∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
    2 ^ (3 * n + 3) * (‖x - z₁‖ * ‖x - z₂‖ * ‖x - z₃‖ * ∏ j, ‖x - v j‖) ^ 3 := by
  have near (a b : ℂ) (h : ‖x - a‖ ≤ ‖x - b‖) : ‖b - a‖ ≤ 2 * ‖x - b‖ := by
    calc ‖b - a‖ ≤ ‖b - x‖ + ‖x - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ 2 * ‖x - b‖ := by rw [norm_sub_rev b]; linarith
  have tail : (∏ j, (‖v j - z₁‖ * ‖v j - z₂‖ * ‖v j - z₃‖)) ≤
      ∏ j, ((2 * ‖x - v j‖) ^ 3) := by
    apply prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro j _
    rw [pow_succ, pow_two]
    gcongr
    · exact near _ _ (h₁₂.trans (h₂₃.trans (hv j)))
    · exact near _ _ (h₂₃.trans (hv j))
    · exact near _ _ (hv j)
  have first : ‖x - z₁‖ ^ 6 ≤ ‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖ := by
    calc _ = ‖x - z₁‖ ^ 3 * ‖x - z₁‖ ^ 2 * ‖x - z₁‖ := by ring
         _ ≤ _ := by
           gcongr
           exact h₁₂.trans h₂₃
  calc
    _ ≤ (‖x - z₁‖ ^ 3 * ‖x - z₂‖ ^ 2 * ‖x - z₃‖) *
        ((2 * ‖x - z₂‖) * (2 * ‖x - z₃‖) * (2 * ‖x - z₃‖) * ∏ j, (2 * ‖x - v j‖)^3) := by
          gcongr
          · exact near _ _ h₁₂
          · exact near _ _ (h₁₂.trans h₂₃)
          · exact near _ _ h₂₃
    _ = _ := by
      rw [prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_add,
        Nat.mul_comm 3 n, pow_mul]
      ring
end GammaMeasure
