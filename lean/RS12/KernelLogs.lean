module
/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in lean/LSG/LICENSE (see NOTICE).
Modified in 2026 for gamma-measure: module header, Mathlib v4.37 API updates, and kernel arithmetic.
Authors: Akula, PNT+ contributors
-/
public import GammaScalarArithmetic

@[expose] public section
namespace RS12Factorial

private theorem log_le_of_endpoint {q u : ℚ}
    (hc : (GammaMeasure.Scalar.logRat q).ok && decide ((GammaMeasure.Scalar.logRat q).hi ≤ u)) :
    Real.log (q : ℝ) ≤ (u : ℝ) := by
  obtain ⟨ok, hi⟩ := Bool.and_eq_true_iff.mp hc
  exact ((GammaMeasure.Scalar.logRat q).sound ok).2.trans (by exact_mod_cast of_decide_eq_true hi)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_two : Real.log 2 ≤ 0.693148 := by
  have h := log_le_of_endpoint (q := 2) (u := 693148/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_three : Real.log 3 ≤ 1.098613 := by
  have h := log_le_of_endpoint (q := 3) (u := 1098613/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_five : Real.log 5 ≤ 1.609438 := by
  have h := log_le_of_endpoint (q := 5) (u := 1609438/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_seven : Real.log 7 ≤ 1.945911 := by
  have h := log_le_of_endpoint (q := 7) (u := 1945911/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_eleven : Real.log 11 ≤ 2.397896 := by
  have h := log_le_of_endpoint (q := 11) (u := 2397896/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in
-- This fixed Taylor endpoint check is evaluated by the kernel using exact rationals.
theorem kernel_log_thirteen : Real.log 13 ≤ 2.564950 := by
  have h := log_le_of_endpoint (q := 13) (u := 2564950/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

end RS12Factorial
