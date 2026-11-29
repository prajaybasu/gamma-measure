module
public import GammaHexJets
public import GammaExtrapolation

/-!
# The elliptic germ and its change of parameter

The square of the inverse differential and its constant term identify its
branch uniquely. In the displacement variable the equation for the second
derivative bounds each coefficient of the horizontal coordinate. Together these
give the approximation bound after substitution and multiplication by sigma.
-/

@[expose] public section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
abbrev hexKernel (K : Type*) [Field K] := PowerSeries.mk (fun n ↦ (hexKernelCoeff n : K))

theorem hex_kernel_ode :
    derivative (hexKernel K) - C 4 * (X^3 * derivative (hexKernel K)) =
      C 6 * (X^2 * hexKernel K) := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative]
  cases n with
  | zero => norm_num [hexKernel,hexKernelCoeff]
  | succ n =>
    cases n with
    | zero => norm_num [hexKernel,hexKernelCoeff]
    | succ n =>
      cases n with
      | zero => norm_num [hexKernel,hexKernelCoeff,Nat.centralBinom]
      | succ n =>
        simp only [hexKernel, coeff_mk, Nat.cast_add, Nat.cast_one, le_add_iff_nonneg_left, zero_le,
            ↓reduceIte, Nat.reduceSubDiff, coeff_derivative]
        have hn : ((n:K)+3+1)*(hexKernelCoeff (n+1+3):K) =
            (4*((n:K)+1)+6)*(hexKernelCoeff (n+1):K) := by
          exact_mod_cast hex_kernel_recurrence (n+1)
        simp only [show n+1+3=n+3+1 by omega] at hn
        linear_combination hn

theorem series_eq_of_derivative {f g : K⟦X⟧}
    (h : derivative f = derivative g) (h0 : coeff 0 f = coeff 0 g) : f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ n =>
    have he := congrArg (coeff (R:=K) n) h
    simp only [coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) he

theorem hex_kernel_square :
    (1 - C (4:K) * X^3) * hexKernel K ^ 2 = 1 := by
  apply series_eq_of_derivative
  · have he := hex_kernel_ode (K:=K)
    norm_num [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_X] at he ⊢
    simp only [map_ofNat] at he ⊢
    linear_combination 2 * hexKernel K * he
  · norm_num [coeff_zero_eq_constantCoeff,hexKernel,hexKernelCoeff]

/-- The algebraic local curve equation and choice of sheet determine the kernel. -/
theorem hex_kernel_unique (B : K⟦X⟧) (hb : coeff 0 B = 1)
    (hsq : (1 - C (4 : K) * X ^ 3) * B ^ 2 = 1) : B = hexKernel K := by
  have h₁ := hex_kernel_square (K:=K)
  have hz : (1-C (4:K)*X^3)*(B-hexKernel K)*(B+hexKernel K) = 0 := by
    linear_combination hsq - h₁
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h,zero_mul] at hsq; exact (zero_ne_one hsq).elim
    · exact sub_eq_zero.mp h
  · have h := congrArg (coeff (R:=K) 0) h
    rw [coeff_zero_eq_constantCoeff] at hb
    norm_num [hexKernel,hexKernelCoeff,hb] at h

/-- Identify any formal elliptic germ with these coefficients from its value, its
normalized inverse differential, and the equation for the zeta derivative. -/
theorem hex_vertical_identification (row : ℤ) (s x y : K) (B Z : K⟦X⟧)
    (hb : coeff 0 B = 1) (hsq : (1 - C (4 : K) * X ^ 3) * B ^ 2 = 1)
    (hz : coeff 0 Z = -2 * ((row : K) + 1 / 3) * x)
    (hd : derivative Z = C s * (C y + X) * B) : Z = hexVertical row s x y := by
  rw [hex_kernel_unique _ hb hsq] at hd
  exact series_eq_of_derivative (hd.trans (hex_primitive_ode row s x y).symm)
    (hz.trans (by simp [hexVertical,hexLinear]))


theorem hex_row_budget (row : ℤ) (M : ℝ) (hr : |(row : ℝ)| ≤ (M - 1) / 2) :
    2 * |(row : ℝ) + 1/3| ≤ M := by
  have h := abs_add_le (row:ℝ) (1/3:ℝ)
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1/3:ℝ))] at h
  linarith

theorem hex_distinct_rows {K : Type*} [Field K] [CharZero K] (s x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (hexVertical row s x y)) := by
  intro row row' he
  simp only [hexVertical,hexLinear,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi

/-- Coefficient majorant for the local uniformizing coordinate on the cubic
y² = 4x³ − 1, obtained from x'' = 6x². -/
theorem hex_parameter_coeff (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : derivative (derivative V) = C 6 * V ^ 2) (n : ℕ) :
    ‖coeff n V‖ ≤ 8^(n-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [atZero]
    rcases n with _ | n
    · simpa using unit
    have recur := congrArg (coeff (R:=ℂ) n) ode
    rw [coeff_C_mul] at recur
    simp only [coeff_derivative,pow_two,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at recur
    have le8 (k : ℕ) (hk : k ≤ n) : ‖coeff k V‖ ≤ 8^k :=
      (ih k (by omega)).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have prodBound : ‖∑ l ∈ range (n+1), coeff l V * coeff (n-l) V‖ ≤ (n+1)*8^n := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _l ∈ range (n+1), (8:ℝ)^n := by
          apply sum_le_sum; intro l hl
          have hl' : l ≤ n := by simpa using hl
          rw [norm_mul]
          exact (mul_le_mul (le8 l hl') (le8 _ (Nat.sub_le _ _)) (norm_nonneg _) (by
              positivity)).trans_eq
            (by rw [← pow_add]; congr 1; omega)
        _ = _ := by simp
    have hnorm := congrArg norm recur
    have toR (k : ℕ) : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
    simp only [norm_mul,toR] at hnorm
    norm_num at hnorm
    have h := mul_le_mul_of_nonneg_left prodBound (by norm_num : (0:ℝ) ≤ 6)
    rw [← hnorm] at h
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h' : ‖coeff (n+1+1) V‖ * ((n:ℝ)+1+1) ≤ 6*8^n := by
      apply le_of_mul_le_mul_right (a:= (n:ℝ)+1) _ (by positivity)
      convert h using 1
      ring
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n,
      norm_nonneg (coeff (n+1+1) V), mul_nonneg (norm_nonneg (coeff (n+1+1) V)) hn]

theorem hex_parameter_mass (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : derivative (derivative V) = C 6 * V ^ 2) (t : ℕ) :
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  rw [sum_range_succ']; simp only [atZero,norm_zero,zero_div,add_zero]
  have h := sum_le_sum (s:=range t) (fun n _ ↦
    div_le_div_of_nonneg_right (hex_parameter_coeff V atZero unit ode (n+1)) (by positivity :
      (0:ℝ) ≤ 16^(n+1)))
  apply h.trans
  simp only [Nat.add_sub_cancel]
  have eq (n:ℕ) : (8:ℝ)^n/16^(n+1) = (1/16)*(1/2)^n := by
    rw [pow_succ, ← show (8:ℝ)/16 = 1/2 by norm_num, div_pow]; ring
  simp_rw [eq]
  rw [← mul_sum]
  have geom := geom_sum_mul (1/2:ℝ) t
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t]

theorem scaled_power_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (mass : ∀ n, ∑ k ∈ range (n + 1), ‖coeff k V‖ / 16 ^ k ≤ 1 / 8) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l := by
  induction l generalizing t with
  | zero => simpa using hS t
  | succ l ih =>
    rw [pow_succ,mul_comm (V^l) V, ← mul_assoc, mul_right_comm S V (V^l), mul_comm _ V,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ range (t+1), (16^t*W*(1/8:ℝ)^l)*(‖coeff k V‖/16^k) := by
        apply sum_le_sum; intro k hk
        have le : k ≤ t := by simpa using hk
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (ih (t-k)) (norm_nonneg _)).trans_eq
        rw [show (16:ℝ)^t = 16^(t-k)*16^k by rw [← pow_add,Nat.sub_add_cancel le]]
        field_simp
      _ ≤ _ := by
        rw [← mul_sum,pow_succ]
        apply (mul_le_mul_of_nonneg_left (mass t) (by positivity)).trans_eq
        ring


theorem hex_sigma_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (atZero : coeff 0 V = 0) (unit : ‖coeff 1 V‖ ≤ 1)
    (ode : derivative (derivative V) = C 6 * V ^ 2) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l :=
  scaled_power_coeff S V W hW hS (hex_parameter_mass V atZero unit ode) l t

/-- Multiplication by a scalar germ after a change of local parameter is
triangular on normalized Taylor columns. -/
theorem scaled_jet_subst {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S * subst V F) =
      ∑ l ∈ range (t+1), coeff t (S*V^l) * coeff l F := by
  have const0 : constantCoeff V = 0 := by simpa only [coeff_zero_eq_constantCoeff] using h0
  have hV := HasSubst.of_constantCoeff_zero' const0
  have trunc (n : ℕ) (hn : n ≤ t) : coeff n (subst V F) =
      ∑ l ∈ range (t+1), coeff l F * coeff n (V^l) := by
    rw [coeff_subst' hV]; simp only [smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro l hl
    change l ∈ range (t+1)
    by_contra outside
    have hlt : n < l := by simp at outside; omega
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr const0) l) n hlt
    exact hl (by simp [hz])
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ q ∈ range (t+1), ∑ l ∈ range (t+1),
        coeff q S * (coeff l F * coeff (t-q) (V^l)) := by
      apply sum_congr rfl; intro q _
      rw [trunc _ (Nat.sub_le _ _),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
      apply sum_congr rfl; intros; ring

theorem scaled_jet_diagonal {K : Type*} [Field K] (S V : K⟦X⟧) (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S*V^t) = coeff 0 S * (coeff 1 V)^t := by
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff V = 0 by
    simpa only [coeff_zero_eq_constantCoeff] using h0)
  rw [hU,mul_pow,show S * (X^t * U^t) = X^t*(S*U^t) by ring,coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self,coeff_succ_X_mul,coeff_zero_eq_constantCoeff]
  simp

/-- A change of uniformizer preserves the kernel of the truncated jet map.
This also applies to every linear combination of the monomial rows. -/
theorem scaled_jet_kernel {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (h1 : coeff 1 V ≠ 0) (hs : coeff 0 S ≠ 0) (T : ℕ) :
    (∀ n < T, coeff n (S*subst V F) = 0) ↔ (∀ n < T, coeff n F = 0) := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have step := h n hn
      rw [scaled_jet_subst _ _ _ h0, sum_range_succ, scaled_jet_diagonal S V h0] at step
      have hz : (∑ l ∈ range n, coeff n (S*V^l)*coeff l F) = 0 := by
        apply sum_eq_zero; intro l hl
        have lt := mem_range.mp hl
        rw [ih l lt (lt.trans hn),mul_zero]
      rw [hz,zero_add] at step
      exact (mul_eq_zero.mp step).resolve_left (mul_ne_zero hs (pow_ne_zero _ h1))
  · intro h n hn
    rw [scaled_jet_subst _ _ _ h0]
    apply sum_eq_zero; intro l hl
    rw [h l ((Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt hn),mul_zero]

/-- Entrywise approximation for the composed Taylor germ, including its sigma factor. -/
theorem hex_composed_error (row : ℤ) (s x y x' y' : ℂ) (M δ W : ℝ)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M)
    (S V : ℂ⟦X⟧) (hW : 0 ≤ W) (sigma : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (vz : coeff 0 V = 0) (unit : ‖coeff 1 V‖ ≤ 1)
    (ode : derivative (derivative V) = C 6 * V ^ 2) (i j b t : ℕ) (hj : j ≤ b) :
    ‖coeff t (S * subst V (X^i*(hexVertical row s x y)^j)) -
       ∑ l ∈ range (t+1), coeff t (S*V^l) * hexRawJet row s x' y' i j l‖ ≤
      (8/7)*64^t*W*(b*(4*(M+4))^b)*δ := by
  have hd := (norm_nonneg _).trans dx
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  rw [scaled_jet_subst _ _ _ vz, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ hW (by positivity) hd
  · intro l _; exact hex_sigma_coeff S V W hW sigma vz unit ode l t
  · intro l _
    exact (hex_raw_error row s x y x' y' M δ hs hx hy hx' hy' dx dy hr i j b l hj).trans_eq
      (by ring)

/-- Cauchy on the unit circle supplies the coefficient premise for the sigma
factor at a translated node, with the normalized factorial convention. -/
theorem hex_sigma_taylor {S : ℂ⟦X⟧} {f : ℂ → ℂ} {z : ℂ} {R W : ℝ}
    (hW : 0 ≤ W) (analytic : DiffContOnCl ℂ f (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (bound : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ W)
    (taylor : ∀ n, coeff n S = iteratedDeriv n f z / (n.factorial : ℂ)) (n : ℕ) :
    ‖coeff n S‖ ≤ 16^n*W := by
  rw [taylor]
  exact (normalized_jet_at_node n analytic node bound).trans
    (le_mul_of_one_le_left hW (one_le_pow₀ (by norm_num)))

end
end GammaMeasure
