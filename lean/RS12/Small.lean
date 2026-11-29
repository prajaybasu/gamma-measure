module
/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in lean/LSG/LICENSE (see NOTICE).
Modified in 2026 for gamma-measure: module header, Mathlib v4.37 API updates, and kernel arithmetic.
Authors: Akula, PNT+ contributors
-/
public import RS12.Tables
public import GammaScalarArithmetic

@[expose] public section
open Chebyshev Real
namespace RS12Small

-- Compare with a rational whose logarithm is strictly below the desired coefficient.
private theorem base_log : log ((2825908:ℝ)/1000000) < 1.03883 := by
  have step {q u : ℚ}
      (hc : (GammaMeasure.Scalar.logRat q).ok && decide ((GammaMeasure.Scalar.logRat q).hi < u)) :
      Real.log (q : ℝ) < (u : ℝ) := by
    obtain ⟨ok, hi⟩ := Bool.and_eq_true_iff.mp hc
    exact ((GammaMeasure.Scalar.logRat q).sound ok).2.trans_lt
      (by exact_mod_cast of_decide_eq_true hi)
  have h := step (q := 2825908 / 1000000) (u := 103883 / 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 20000 in
private theorem small_lcm : ∀ n : Fin 601,
    Nat.lcmUpto n * 1000000^(n:ℕ) ≤ 2825908^(n:ℕ) := by decide +kernel

theorem small {x : ℝ} (hx : 0 < x) (h600 : x ≤ 600) : ψ x < RS_prime.c₀ * x := by
  let n := ⌊x⌋₊
  have hn : n ≤ 600 := Nat.floor_le_of_le (by exact_mod_cast h600)
  have hfloor : (n:ℝ) ≤ x := Nat.floor_le hx.le
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  change log (Nat.lcmUpto n : ℝ) < 1.03883 * x
  rcases Nat.eq_zero_or_pos n with z|pos
  · have hzero : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
    rw [z, hzero, Nat.cast_one, log_one]
    positivity
  have ord := small_lcm ⟨n,by omega⟩
  change Nat.lcmUpto n * 1000000^n ≤ 2825908^n at ord
  have b : (Nat.lcmUpto n : ℝ) ≤ ((2825908:ℝ)/1000000)^n := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast ord
  have lp : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have l := log_le_log lp b
  rw [log_pow] at l
  calc
    _ ≤ _ := l
    _ < n*1.03883 := mul_lt_mul_of_pos_left base_log (by exact_mod_cast pos)
    _ ≤ _ := by linarith

-- Bridge for the finite square-root estimate: 600 exceeds (0.94 / 0.03883)^2.
private theorem sqrt_bridge {x : ℝ} (hx : 600 ≤ x)
    (h : |ψ x - x| ≤ 0.94 * sqrt x) : ψ x < RS_prime.c₀ * x := by
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hn := Real.sqrt_nonneg x
  have hl : 24 < sqrt x := by nlinarith
  have ha := le_abs_self (ψ x - x)
  dsimp [RS_prime.c₀]
  nlinarith

-- Any explicit relative error less than the available margin suffices.
private theorem error_bridge {x ε : ℝ} (hx : 0 < x) (hε : ε < 0.03883)
    (h : |ψ x - x| ≤ ε * x) : ψ x < RS_prime.c₀ * x := by
  have := le_abs_self (ψ x - x)
  have := mul_lt_mul_of_pos_right hε hx
  dsimp [RS_prime.c₀]
  linarith
end RS12Small
