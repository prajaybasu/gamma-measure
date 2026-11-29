module
public import GammaHexJets

/-!
# Absolute affine heights of Taylor columns

A single integer clears the integration denominators of the whole column.
At an infinite place the coefficient sum supplies the local bound. The
product formula combines the two bounds with the absolute height normalization.
Only the estimate for the logarithm of the lcm uses Rosser–Schoenfeld.
-/

@[expose] public section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section

/-- Common denominator for every monomial in one Taylor column. -/
def jetDen (b t : ℕ) := 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id

theorem jetDen_succ (b t : ℕ) :
    jetDen (b+1) t = jetDen b t * (3*(Icc 1 (t/(b+1))).lcm id) := by
  unfold jetDen
  rw [Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last]; ring

theorem jetDen_dvd {j b : ℕ} (h : j ≤ b) (t : ℕ) : jetDen j t ∣ jetDen b t := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (by rw [jetDen_succ]; exact dvd_mul_right _ _)

theorem jetDen_pos (b t : ℕ) : 0 < jetDen b t := by
  induction b with
  | zero => simp [jetDen]
  | succ b ih =>
    rw [jetDen_succ]
    apply Nat.mul_pos ih (Nat.mul_pos (by decide) _)
    apply Nat.pos_of_ne_zero
    simp [Finset.lcm_eq_zero_iff]

variable {K : Type*} [Field K] [NumberField K]

theorem finite_nat (v : FinitePlace K) (n : ℕ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_natCast_le_one
    (map_zero_le v 1) (map_one v)

theorem finite_integer (v : FinitePlace K) (n : ℤ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_intCast_le_one
    (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem hex_vertical_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A) (l : ℕ) :
    v (((3*max 1 l : ℕ):K) * coeff l (hexVertical row s x y)) ≤ A := by
  have hA₀ := zero_le_one.trans hA
  cases l with
  | zero =>
    have eq : (((3*max 1 0 : ℕ):K) * coeff 0 (hexVertical row s x y)) =
        (((-2*(3*row+1):ℤ):K) * x) := by simp [hexVertical,hexLinear]; ring
    rw [eq,map_mul]
    exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val x) zero_le_one).trans_eq
        (one_mul _)
  | succ n =>
    let z : ℕ := if n=0 then 0 else hexKernelCoeff (n-1)
    have eq : (((3*max 1 (n+1):ℕ):K) * coeff (n+1) (hexVertical row s x y)) =
        (3:K)*s*(y*hexKernelCoeff n + z) := by
      have nz : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [hexVertical, hexLinear, z, apply_ite Nat.cast]
      field_simp
    rw [eq,map_mul,map_mul]
    have h3 : v (3:K) ≤ 1 := by exact_mod_cast finite_nat v 3
    have h3s := (mul_le_mul h3 hs (apply_nonneg v.val s) zero_le_one).trans_eq (one_mul _)
    have hyc : v (y * (hexKernelCoeff n : K)) ≤ A := by
      rw [map_mul]
      exact (mul_le_mul hy (finite_nat v _) (apply_nonneg v.val _) hA₀).trans_eq (mul_one _)
    have hz := (FinitePlace.add_le v (y*(hexKernelCoeff n:K)) (z:K)).trans
      (max_le hyc ((finite_nat v z).trans hA))
    exact (mul_le_mul h3s hz (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)

/-- A common denominator for powers of any integrated series with the
indicated single-coefficient finite-place bound. -/
theorem jetDen_power (v : FinitePlace K) (f : K⟦X⟧) (A : ℝ) (hA : 1 ≤ A)
    (boundCoeff : ∀ l, v (((3 * max 1 l : ℕ) : K) * coeff l f) ≤ A)
    (j b q t : ℕ) (hj : j ≤ b) (hq : q ≤ t) :
    v ((jetDen b t : K) * coeff q (f^j)) ≤ A^b := by
  classical
  have hA₀ := zero_le_one.trans hA
  rw [show f^j = ∏ _a : Fin j, f by simp, coeff_prod, mul_sum]
  apply finitePlace_finset_sum_le _ _ _ _ (pow_nonneg hA₀ _)
  intro l hl
  let d (a : Fin j) := 3*max 1 (l a)
  have ht : ∑ a : Fin j, l a ≤ t  := (mem_finsuppAntidiag.mp hl).1.le.trans hq
  obtain ⟨c,hc⟩ := (column_denominator (fun a ↦ l a) d ht (fun _ ↦ dvd_refl _)).trans
    (jetDen_dvd hj t)
  have eq : (jetDen b t : K) * (∏ a : Fin j, coeff (l a) f) =
      (c:K) * ∏ a : Fin j, (d a : K) * coeff (l a) f := by
    rw [hc, Nat.cast_mul, Nat.cast_prod, prod_mul_distrib]; ring
  rw [eq,map_mul,map_prod]
  have bound := Finset.prod_le_prod₀ (s := univ) (fun (a : Fin j) _ ↦
    apply_nonneg v.val ((d a : K)*coeff (l a) f))
    (fun a _ ↦ boundCoeff (l a))
  simp only [prod_const,card_univ,Fintype.card_fin] at bound
  exact ((mul_le_mul (finite_nat v c) bound (prod_nonneg fun a _ ↦ apply_nonneg v.val _) zero_le_one
    ).trans_eq (one_mul _)).trans (pow_le_pow_right₀ hA hj)
/-- The same denominator clears all summands and all rows of the column at every finite place. -/
theorem hex_raw_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) :
    v ((jetDen b t : K) * hexRawJet row s x y i j t) ≤ A^b := by
  rw [hexRawJet, coeff_X_pow_mul']
  split
  · exact jetDen_power v _ A hA (hex_vertical_finite v row s x y A hA hs hx hy) j b _ t hj
      (Nat.sub_le _ _)
  · simpa using pow_nonneg (zero_le_one.trans hA) b

/-- Combine an archimedean size factor and a finite-place common denominator.
The factor contributed by the latter is exactly log D in absolute height. -/
theorem height_of_local_budgets {ι κ : Type*} [Finite ι] [Finite κ]
    (raw : ι → K) (param : κ → K) (D b : ℕ) (C : ℝ) (hD : 0 < D) (hC : 1 ≤ C)
    (arch : ∀ (v : InfinitePlace K) i, v (raw i) ≤ C * (⨆ k, v (affineLift param k)) ^ b)
    (finite : ∀ (v : FinitePlace K) i, v ((D : K) * raw i) ≤ (⨆ k, v (affineLift param k)) ^ b) :
    absAffLogHeight raw ≤ Real.log D + Real.log C + b * absAffLogHeight param := by
  classical
  let a (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift param k)
  let u (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift raw k)
  let n := Module.finrank ℚ K
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hc₀ := zero_lt_one.trans_le hC
  have arch' (v : InfinitePlace K) : u v.val ≤ C*(a v.val)^b := by
    apply ciSup_le; intro i
    cases i with
    | none =>
      simpa [a, affineLift, InfinitePlace.coe_apply] using one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => exact arch v i
  have finite' (v : FinitePlace K) : v (D:K)*u v.val ≤ (a v.val)^b := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift raw k))
    change v _ * (⨆ k, v (affineLift raw k)) ≤ _
    rw [← hi]
    cases i with
    | none =>
      simpa [a, affineLift, FinitePlace.coe_apply] using (finite_nat v D).trans
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => simpa [a, affineLift,map_mul, FinitePlace.coe_apply] using finite v i
  have hu : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ u v.val) :=
    hasFiniteMulSupport_iSup_affineLift raw
  have ha : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ a v.val) :=
    hasFiniteMulSupport_iSup_affineLift param
  have hdv := FinitePlace.hasFiniteMulSupport hd
  have hf : (∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (∏ᶠ v : FinitePlace K, a v.val)^b := by
    rw [← finprod_mul_distrib hdv hu, finprod_pow ha]
    apply finprod_le_finprod₀ (hdv.mul hu) (fun v ↦ mul_nonneg (apply_nonneg v.val _)
      (iSup_affineLift_nonneg v.val raw)) _ finite'
    exact ha.pow b
  have hi : (∏ v : InfinitePlace K, (u v.val)^v.mult) ≤
      C^n * (∏ v : InfinitePlace K, (a v.val)^v.mult)^b := by
    calc
      _ ≤ ∏ v : InfinitePlace K, (C*(a v.val)^b)^v.mult :=
        prod_le_prod₀ (fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val raw) _)
          (fun v _ ↦ pow_le_pow_left₀ (iSup_affineLift_nonneg v.val raw) (arch' v) _)
      _ = _ := by simp_rw [mul_pow, pow_right_comm (a _ ) b]; rw [prod_mul_distrib,
                       prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, prod_pow]
  have pf := NumberField.prod_abs_eq_one hd
  have dinf (v : InfinitePlace K) : v (D:K) = D := by
    rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  simp_rw [dinf] at pf
  rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at pf
  have mulbd : mulAffHeight raw ≤ (D:ℝ)^n * C^n * (mulAffHeight param)^b := by
    rw [mulAffHeight_eq, mulAffHeight_eq, mul_pow]
    change (∏ v : InfinitePlace K, (u v.val)^v.mult) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (D:ℝ)^n*C^n*((∏ v : InfinitePlace K, (a v.val)^v.mult)^b * (∏ᶠ v : FinitePlace K, a v.val)^b)
    calc
      _ = (D:ℝ)^n * ((∏ v : InfinitePlace K, (u v.val)^v.mult) *
          ((∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val))) := by
            have h := congrArg (fun z : ℝ ↦ z * (∏ v : InfinitePlace K, (u v.val)^v.mult) *
                (∏ᶠ v : FinitePlace K, u v.val)) pf
            simp only [one_mul] at h
            simpa only [mul_assoc,mul_left_comm,mul_comm,n] using h.symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul hi hf
          (mul_nonneg (finprod_nonneg fun v ↦ apply_nonneg v.val _)
            (finprod_nonneg fun v ↦ iSup_affineLift_nonneg v.val raw))
          (mul_nonneg (pow_nonneg hc₀.le _) (pow_nonneg (prod_nonneg fun v _ ↦
            pow_nonneg (iSup_affineLift_nonneg v.val param) _) _))) (by positivity)).trans_eq
        ring
  have logs := Real.log_le_log (mulAffHeight_pos raw) mulbd
  rw [Real.log_mul (by positivity) (pow_pos (mulAffHeight_pos param) b).ne',
      Real.log_mul (by positivity) (pow_pos hc₀ n).ne', Real.log_pow, Real.log_pow,
          Real.log_pow] at logs
  change Real.log (mulAffHeight raw) / n ≤ _ + _ + _ * (Real.log (mulAffHeight param) / n)
  rw [div_le_iff₀ hn]
  convert logs using 1
  field_simp

/-- The only analytic number theory input in this denominator estimate is the
stated Chebyshev bound for the log of an lcm. -/
theorem jetDen_log (b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    Real.log (jetDen b t) ≤ b*Real.log 3 + 1.03883*t*(1+Real.log b) := by
  have positive (n : ℕ) : (0:ℝ) < ((Icc 1 n).lcm id : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simp [Finset.lcm_eq_zero_iff])
  have denom (j : Fin b) : Real.log ((Icc 1 (t/(j.val+1))).lcm id : ℕ) ≤
      (1.03883*t)*((j.val:ℝ)+1)⁻¹ := by
    apply (rs _).trans
    convert mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=j.val+1)) (by norm_num :
      (0:ℝ) ≤ 1.03883) using 1
    push_cast; rw [div_eq_mul_inv]; ring
  have harmonic' : ∑ j : Fin b, ((j.val:ℝ)+1)⁻¹ ≤ 1+Real.log b := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j:ℝ)+1)⁻¹)]
    simpa [harmonic] using harmonic_le_one_add_log b
  simp only [jetDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (prod_pos (fun _ _ ↦ positive _)).ne', Real.log_pow,
    Real.log_prod (fun _ _ ↦ (positive _).ne')]
  apply add_le_add_right
  apply (sum_le_sum (fun j _ ↦ denom j)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left harmonic' (by positivity)

/-- Absolute height of the full hexagonal column with all monomials in the
given rectangle. Either choice of the sign of the local square root is allowed. -/
theorem hex_column_height (row : ℤ) (sign : Bool) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      hexRawJet row (if sign then 1 else -1) (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+1.03883*(1+Real.log b)) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let s : K := if sign then 1 else -1
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ hexRawJet row s (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(M+4)^b := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    have hs : ‖v.embedding s‖ ≤ 1 := by cases sign <;> simp [s]
    change v (hexRawJet row s (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq, hex_raw_map]
    apply (hex_raw_arch row _ _ _ M A hA hs
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1)
      hr ij.1 ij.2 t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hb : ij.2.val ≤ b := Nat.le_of_lt_succ ij.2.isLt
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hb) (by positivity : (0:ℝ) ≤
        4^t)).trans_eq
    rw [mul_pow,mul_assoc]
  · intro v ij
    have hs : v s ≤ 1 := by cases sign <;> simp [s]
    exact hex_raw_finite v row s _ _ _ (one_le_iSup_affineLift v.val p) hs
      (apply_le_iSup_affineLift v.val p 0) (apply_le_iSup_affineLift v.val p 1)
      ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)

end
end GammaMeasure
