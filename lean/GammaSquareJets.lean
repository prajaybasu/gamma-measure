module
public import GammaHexHeight
public import GammaHexGerm

/-!
# Integral square-lattice jets

Write T = (1 − x)/2. Its cubic equation is invertible for composition over
the integers. On the radius-1/4 disk the truncated sums of absolute coefficients
bound T by 1/8, x by 5/4, and the inverse Jacobian by 32/5. These estimates
give the local height and approximation constants without taking limits.
-/

@[expose] public section
namespace GammaMeasure
open Finset PowerSeries
noncomputable section

/-- Sum of the first n absolute coefficients at radius 1/R. -/
def jetMass (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) := ∑ i ∈ range n, ‖coeff i F‖ / R^i

theorem jetMass_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (F : ℂ⟦X⟧) : 0 ≤ jetMass R n F :=
  sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hR _)

theorem jetMass_mul {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F*G) ≤ jetMass R n F * jetMass R n G := by
  let w (F : ℂ⟦X⟧) (i : ℕ) := ‖coeff i F‖ / R^i
  change (∑ i ∈ range n, w (F*G) i) ≤ _
  calc
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (i+1), w F k * w G (i-k) := by
      apply sum_le_sum; intro i _
      unfold w
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR.le i)).trans_eq
      rw [sum_div]
      apply sum_congr rfl; intro k hk
      rw [norm_mul,← mul_div_mul_comm,← pow_add,Nat.add_sub_of_le (by simpa using hk : k ≤ i)]
    _ = ∑ i ∈ range n, ∑ k ∈ range (n-i), w F i * w G k := by
      simpa using sum_range_diag_flip n (fun k l ↦ w F k * w G l)
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range n, w F i * w G k := by
      apply sum_le_sum; intro i _
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      intros; dsimp [w]; positivity
    _ = _ := by simp only [jetMass,w,← mul_sum,← sum_mul]

theorem jetMass_add {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F+G) ≤ jetMass R n F + jetMass R n G := by
  unfold jetMass
  rw [← sum_add_distrib]
  apply sum_le_sum; intro i _
  rw [map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR.le _)

theorem jetMass_C_mul (R : ℝ) (n : ℕ) (c : ℂ) (F : ℂ⟦X⟧) :
    jetMass R n (C c * F) = ‖c‖ * jetMass R n F := by
  simp only [jetMass, coeff_C_mul, norm_mul, mul_div_assoc, mul_sum]

theorem jetMass_C (R : ℝ) (n : ℕ) (c : ℂ) :
    jetMass R n (C c) ≤ ‖c‖ := by
  cases n with
  | zero => simp [jetMass]
  | succ n => simp [jetMass,coeff_C, sum_range_succ']

theorem jetMass_X_mul (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) (X*F) = jetMass R n F / R := by
  simp [jetMass,sum_range_succ',coeff_succ_X_mul,pow_succ, ← sum_div,
    div_mul_eq_div_div]

theorem jetMass_X_sq {R : ℝ} (hR : 0 < R) (n : ℕ) :
    jetMass R n (X^2) ≤ 1/R^2 := by
  cases n with
  | zero => simp only [jetMass, range_zero, coeff_X_pow, sum_empty, one_div, inv_nonneg]; positivity
  | succ n =>
    rw [pow_two,jetMass_X_mul]
    cases n with
    | zero => simp only [jetMass, range_zero, sum_empty, zero_div, one_div, inv_nonneg]; positivity
    | succ n =>
      rw [show (X:ℂ⟦X⟧) = X* C 1 by simp,jetMass_X_mul]
      have h := jetMass_C R n 1
      simp only [norm_one] at h
      rw [← div_mul_eq_div_div, ← pow_two]
      exact div_le_div_of_nonneg_right h (by positivity)

theorem jetMass_mul_prev {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧)
    (hF : constantCoeff F = 0) :
    jetMass R (n+1) (F*G) ≤ jetMass R (n+1) F * jetMass R n G := by
  obtain ⟨U,rfl⟩ := X_dvd_iff.mpr hF
  rw [mul_assoc,jetMass_X_mul,jetMass_X_mul]
  exact (div_le_div_of_nonneg_right (jetMass_mul hR n U G) hR.le).trans_eq (by ring)

/-- T = (1 − x)/2 on the square chart v = ℘′/(4i). The cubic identity gives
a uniform bound on all truncated coefficient sums, without a contour argument. -/
theorem square_branch_mass (T : ℂ⟦X⟧) (hz : constantCoeff T = 0)
    (eqn : T * (1 - T) * (1 - 2 * T) = X ^ 2) (n : ℕ) : jetMass 4 n T ≤ 1 / 8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have rep : T = X^2 + T * (C 3*T + C (-2)*T^2) := by
      simp only [map_neg,map_ofNat]
      linear_combination eqn
    have ln := jetMass_nonneg (by norm_num : (0:ℝ) ≤ 4) n T
    have upper : jetMass 4 n (C 3*T+C (-2)*T^2) ≤ 3*(1/8)+2*(1/8)^2 := by
      apply (jetMass_add (by norm_num) _ _ _).trans
      rw [jetMass_C_mul,jetMass_C_mul,pow_two]
      norm_num
      have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n T T).trans (mul_le_mul ih ih ln (by
          norm_num))
      linarith
    have h := jetMass_add (by norm_num : (0:ℝ)<4) (n+1) (X^2) (T*(C 3*T+C (-2)*T^2))
    rw [← rep] at h
    have hp := (jetMass_mul_prev (by norm_num : (0:ℝ)<4) n T _ hz).trans
      (mul_le_mul_of_nonneg_left upper (jetMass_nonneg (by norm_num) _ _))
    linarith [jetMass_X_sq (by norm_num : (0:ℝ)<4) (n+1)]

def squareCubic : ℤ⟦X⟧ := X * (1-X) * (1-2*X)

theorem squareCubic_linear : coeff 1 squareCubic = 1 := by
  rw [squareCubic,mul_assoc,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff]; simp

def squareBranch : ℤ⟦X⟧ :=
  subst (X^2 : ℤ⟦X⟧) (squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one))

def squareHorizontal : ℤ⟦X⟧ := 1-2*squareBranch
def squareJacobian : ℤ⟦X⟧ := 1-6*squareBranch+6*squareBranch^2
def squareRate : ℤ⟦X⟧ := squareJacobian.invOfUnit 1

theorem square_branch_origin : constantCoeff squareBranch = 0 := by
  simp [squareBranch,constantCoeff_subst_X_pow (by decide : 2 ≠ 0)]

theorem square_branch_cubic : squareBranch*(1-squareBranch)*(1-2*squareBranch) = X^2 := by
  let Q := squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one)
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit ..
  have h := subst_substInvOfIsUnit_right squareCubic (by simp [squareCubic]) (squareCubic_linear
      ▸ isUnit_one)
  change subst Q squareCubic = X at h
  rw [squareCubic,← coe_substAlgHom hQ,map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,
    coe_substAlgHom,subst_X hQ] at h
  have hh := congrArg (substAlgHom (R:=ℤ) (HasSubst.X_pow (by decide : 2 ≠ 0)
    (R:=ℤ))) h
  rw [map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,coe_substAlgHom,
      subst_X (HasSubst.X_pow (by decide : 2 ≠ 0))] at hh
  exact hh

theorem square_rate_inverse : squareJacobian * squareRate = 1 := by
  apply mul_invOfUnit
  simp [squareJacobian,square_branch_origin]

def squareVertical {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) : K⟦X⟧ :=
  PowerSeries.mk fun t ↦ match t with
    | 0 => -2*(row:K)*x
    | n+1 => -((coeff n (squareHorizontal*squareRate):ℤ) + y*(coeff n squareRate:ℤ))/(n+1)

def squareRawJet {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) (i j t : ℕ) : K :=
  coeff t ((squareHorizontal.map (Int.castRingHom K))^i*(squareVertical row x y)^j)

theorem square_primitive_ode {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) :
    derivative (squareVertical row x y) =
      -((squareHorizontal.map (Int.castRingHom K) + C y)*squareRate.map (Int.castRingHom K)) := by
  ext n
  rw [coeff_derivative, map_neg,add_mul,map_add,coeff_C_mul,← map_mul,coeff_map,coeff_map]
  simp only [squareVertical,coeff_mk,Int.coe_castRingHom]
  field_simp

local notation "Tℂ" => squareBranch.map (Int.castRingHom ℂ)
local notation "xℂ" => squareHorizontal.map (Int.castRingHom ℂ)
local notation "Bℂ" => squareRate.map (Int.castRingHom ℂ)

theorem square_horizontal_rate (n : ℕ) :
    jetMass 4 n xℂ ≤ 5/4 ∧ jetMass 4 n Bℂ ≤ 32/5 := by
  have z : constantCoeff Tℂ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  have ht := square_branch_mass Tℂ z cubic n
  have eqX : xℂ = C 1 + C (-2)*Tℂ := by
    simp only [squareHorizontal,map_sub,map_mul,map_one,map_neg,map_ofNat]; ring
  have boundX := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) (C (-2)*Tℂ)
  rw [← eqX,jetMass_C_mul] at boundX
  have c1 := jetMass_C 4 n 1
  norm_num at boundX c1
  refine ⟨by linarith, ?_⟩
  have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
  simp only [squareJacobian,map_mul,map_one,map_add,map_sub,map_ofNat,map_pow] at inv
  have rep : Bℂ = C 1 + (C 6*Tℂ + C (-6)*Tℂ^2)*Bℂ := by
    simp only [map_one,map_ofNat,map_neg]
    linear_combination inv
  have hpos := jetMass_nonneg (by norm_num : (0:ℝ)≤4) n Tℂ
  have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n Tℂ Tℂ).trans (mul_le_mul ht ht hpos (by
      norm_num))
  have sum := jetMass_add (by norm_num : (0:ℝ)<4) n (C 6*Tℂ) (C (-6)*Tℂ^2)
  rw [jetMass_C_mul,jetMass_C_mul,pow_two] at sum
  norm_num at sum
  have ku : jetMass 4 n (C 6*Tℂ+C (-6)*Tℂ^2) ≤ 27/32 := by
    simp only [pow_two,map_neg,neg_mul]; linarith
  have pr := (jetMass_mul (by norm_num : (0:ℝ)<4) n (C 6*Tℂ+C (-6)*Tℂ^2) Bℂ).trans
    (mul_le_mul_of_nonneg_right ku (jetMass_nonneg (by norm_num) _ _))
  have e := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) ((C 6*Tℂ+C (-6)*Tℂ^2)*Bℂ)
  rw [← rep,map_one] at e
  linarith

theorem jetMass_neg (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R n (-F) = jetMass R n F := by simp [jetMass]

theorem jetMass_primitive {R : ℝ} (hR : 0 < R) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) F ≤ ‖coeff 0 F‖ + jetMass R n (derivative F) / R := by
  simp only [jetMass,sum_range_succ',pow_zero,div_one]
  rw [add_comm,add_le_add_iff_left,sum_div]
  apply sum_le_sum; intro k _
  rw [coeff_derivative,norm_mul,← div_mul_eq_div_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (norm_nonneg _)
  have ek : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
  rw [ek]; linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem square_vertical_mass (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (n : ℕ) :
    jetMass 4 n (squareVertical row x y) ≤ (M+4)*A := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have ha := zero_le_one.trans hA
  cases n with
  | zero => simp only [jetMass, range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have bound := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y)
    rw [square_primitive_ode,jetMass_neg] at bound
    have z : ‖coeff 0 (squareVertical row x y)‖ ≤ M*A := by
      simp only [squareVertical,coeff_mk,norm_mul,norm_neg,Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr hx (norm_nonneg _) hm
    obtain ⟨hxg,hbg⟩ := square_horizontal_rate n
    have h1 := (jetMass_add (by norm_num : (0:ℝ)<4) n xℂ (C y)).trans
      (add_le_add hxg ((jetMass_C _ n y).trans hy))
    have h2 := (jetMass_mul (by norm_num : (0:ℝ)<4) n (xℂ+C y) Bℂ).trans
      (mul_le_mul h1 hbg (jetMass_nonneg (by norm_num) _ _) (by positivity))
    linarith

theorem jetMass_pow {R U : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (n : ℕ) (F : ℂ⟦X⟧)
    (hF : jetMass R n F ≤ U) (j : ℕ) : jetMass R n (F^j) ≤ U^j := by
  induction j with
  | zero => simpa using jetMass_C R n 1
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (jetMass_mul hR _ _ _).trans
      (mul_le_mul ih hF (jetMass_nonneg hR.le _ _) (pow_nonneg (zero_le_one.trans hU) _))

theorem jetMass_coeff {R : ℝ} (hR : 0 < R) (F : ℂ⟦X⟧) (t : ℕ) :
    ‖coeff t F‖ ≤ R^t * jetMass R (t+1) F := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos hR t)]
  exact single_le_sum (fun i _ ↦ div_nonneg (norm_nonneg (coeff i F)) (pow_nonneg hR.le i))
    (mem_range.mpr (Nat.lt_succ_self t))

theorem square_raw_arch (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (i j t : ℕ) :
    ‖squareRawJet row x y i j t‖ ≤ 4^t * ((5/4)^i * ((M+4)*A)^j) := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (jetMass_mul (by norm_num : (0:ℝ)<4) _ _ _).trans
  exact mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
    (jetMass_pow (by norm_num) h1 _ _ (square_vertical_mass row x y M A hA hx hy hr _) j)
    (jetMass_nonneg (by norm_num) _ _) (by positivity)

theorem square_raw_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (e : K →+* L) (row : ℤ) (x y : K) (i j t : ℕ) :
    e (squareRawJet row x y i j t) = squareRawJet row (e x) (e y) i j t := by
  have vert : (squareVertical row x y).map e = squareVertical row (e x) (e y) := by
    ext n
    cases n with
    | zero => norm_num [squareVertical,map_ofNat]
    | succ n => simp [squareVertical]
  have hor : (squareHorizontal.map (Int.castRingHom K)).map e =
      squareHorizontal.map (Int.castRingHom L) := by ext n; simp
  simp only [squareRawJet,← coeff_map,map_mul,map_pow,vert,hor]

open NumberField in
theorem square_raw_finite {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    (row : ℤ) (x y : K) (A : ℝ) (hA : 1 ≤ A) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) : v ((jetDen b t : K)*squareRawJet row x y i j t) ≤ A^b := by
  have ha := zero_le_one.trans hA
  have hc (l : ℕ) : v (((3 * max 1 l : ℕ) : K) * coeff l (squareVertical row x y)) ≤ A := by
    cases l with
    | zero =>
      have eq : (((3*max 1 0 : ℕ):K)*coeff 0 (squareVertical row x y)) =
          ((-6*row:ℤ):K)*x := by simp [squareVertical]; ring
      rw [eq,map_mul]
      exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
    | succ n =>
      let u := coeff n (squareHorizontal*squareRate)
      let z := coeff n squareRate
      have eq : (((3*max 1 (n+1) : ℕ):K)*coeff (n+1) (squareVertical row x y)) =
          ((-3:ℤ):K)*((u:K)+y*(z:K)) := by
        simp [squareVertical,u,z]; field_simp; ring
      rw [eq,map_mul]
      have h2 : v (y*(z:K)) ≤ A := by
        rw [map_mul]; exact (mul_le_mul hy (finite_integer v _) (apply_nonneg v.val _)
            ha).trans_eq (mul_one _)
      have sum := (FinitePlace.add_le v (u:K) (y*(z:K))).trans (max_le ((finite_integer v
          u).trans hA) h2)
      exact (mul_le_mul (finite_integer v _) sum (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
  rw [squareRawJet,← map_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply finitePlace_finset_sum_le v _ _ _ (pow_nonneg ha b)
  intro k _
  rw [coeff_map,mul_left_comm,map_mul]
  exact (mul_le_mul (finite_integer v _) (jetDen_power v _ A hA hc j b _ t hj (Nat.sub_le _ _))
    (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)

open NumberField in
theorem square_column_height {K : Type*} [Field K] [NumberField K] (row : ℤ) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+1.03883*(1+Real.log b)) + a*Real.log (5/4) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ squareRawJet row (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(5/4)^a*(M+4)^b := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by linarith))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    change v (squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq,square_raw_map]
    apply (square_raw_arch row _ _ M A hA
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1) hr _ _
          t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hu := mul_le_mul (pow_le_pow_right₀ (by norm_num : 1 ≤ (5/4:ℝ)) (Nat.le_of_lt_succ
        ij.1.isLt))
      (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ ij.2.isLt)) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4:ℝ)^t)).trans_eq (by
      rw [mul_pow]; ring)
  · intro v ij
    exact square_raw_finite v row _ _ _ (one_le_iSup_affineLift v.val p)
        (apply_le_iSup_affineLift v.val p 0)
      (apply_le_iSup_affineLift v.val p 1) ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)

theorem square_vertical_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (n : ℕ) :
    jetMass 4 n (squareVertical row x y - squareVertical row x' y') ≤ (M+4)*δ := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  cases n with
  | zero => simp only [jetMass, range_zero, map_sub, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have deriv : derivative (squareVertical row x y - squareVertical row x' y') = -(C (y-y')*Bℂ)
        := by
      rw [map_sub,square_primitive_ode,square_primitive_ode,map_sub]; ring
    have z : ‖coeff 0 (squareVertical row x y-squareVertical row x' y')‖ ≤ M*δ := by
      simp only [map_sub,squareVertical,coeff_mk, ← mul_sub,norm_mul,norm_neg]
      rw [Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr dx (norm_nonneg _) hm
    have h := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y-squareVertical
        row x' y')
    rw [deriv,jetMass_neg,jetMass_C_mul] at h
    have hdv := mul_le_mul dy (square_horizontal_rate n).2 (jetMass_nonneg (by norm_num) _ _) hd
    linarith

theorem jetMass_pow_sub {R U δ : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (n : ℕ)
    (F G : ℂ⟦X⟧) (hf : jetMass R n F ≤ U) (hg : jetMass R n G ≤ U)
    (hd : jetMass R n (F - G) ≤ U * δ) (j : ℕ) :
    jetMass R n (F^j-G^j) ≤ j*U^j*δ := by
  induction j with
  | zero => simp [jetMass]
  | succ j ih =>
    rw [show F^(j+1)-G^(j+1) = (F^j-G^j)*F + G^j*(F-G) by ring]
    apply (jetMass_add hR _ _ _).trans
    apply (add_le_add ((jetMass_mul hR _ _ _).trans (mul_le_mul ih hf (jetMass_nonneg hR.le _ _)
        (by positivity)))
      ((jetMass_mul hR _ _ _).trans (mul_le_mul (jetMass_pow hR hU _ _ hg j) hd
        (jetMass_nonneg hR.le _ _) (by positivity)))).trans_eq
    push_cast; ring

theorem square_raw_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ)| ≤ M)
    (i j a b t : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖squareRawJet row x y i j t - squareRawJet row x' y' i j t‖ ≤
      4^t * ((5/4)^a*b*(4*(M+4))^b)*δ := by
  let U := (M+4)*4
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  have hU : 1 ≤ U := by dsimp [U]; linarith
  let n := t+1
  have m₁ := square_vertical_mass row x y M 4 (by norm_num) hx hy hr n
  have m₂ := square_vertical_mass row x' y' M 4 (by norm_num) hx' hy' hr n
  have diff := (square_vertical_error row x y x' y' M δ hr dx dy n).trans
    (mul_le_mul_of_nonneg_right (show M+4 ≤ U by dsimp [U]; linarith) hd)
  have power := jetMass_pow_sub (by norm_num : (0:ℝ)<4) hU hd n _ _ m₁ m₂ diff j
  have hb := (jetMass_mul (by norm_num : (0:ℝ)<4) n (xℂ^i) _).trans
    (mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
      power (jetMass_nonneg (by norm_num) _ _) (by positivity))
  simp only [squareRawJet,← map_sub,← mul_sub]
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4:ℝ)^t)).trans
  rw [mul_comm 4 (M+4)]
  change _ ≤ 4^t*((5/4)^a*b*U^b)*δ
  calc
    _ = 4^t * ((5/4)^i*j*U^j)*δ := by ring
    _ ≤ _ := by gcongr; norm_num

/-- In the original displacement variable let H = ℘ − 1 and V = ℘′/(4i).
The two differential equations give majorants on the radius-1/16 disk. -/
theorem square_parameter_mass (H V : ℂ⟦X⟧) (hz : coeff 0 H = 0) (vz : coeff 0 V = 0)
    (eqH : derivative H = C (4 * Complex.I) * V)
    (eqV : derivative V = C (-Complex.I) * (C 1 + C 3 * H + C (3 / 2) * H ^ 2)) (n : ℕ) :
    jetMass 16 n H ≤ 1/8 ∧ jetMass 16 n V ≤ 1/8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have h := jetMass_primitive (by norm_num : (0:ℝ)<16) n H
    rw [hz,eqH,jetMass_C_mul] at h
    norm_num [norm_mul] at h
    have v := jetMass_primitive (by norm_num : (0:ℝ)<16) n V
    rw [vz,eqV,jetMass_C_mul] at v
    norm_num at v
    have ha := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1) (C 3*H)
    have hb := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1 + C 3*H) (C (3/2)*H^2)
    rw [jetMass_C_mul] at ha hb
    have one := jetMass_C 16 n 1
    have hs := (jetMass_mul (by norm_num : (0:ℝ)<16) n H H).trans
      (mul_le_mul ih.1 ih.1 (jetMass_nonneg (by norm_num) _ _) (by norm_num))
    simp only [pow_two] at hb
    norm_num [norm_div] at one ha hb v
    simp only [pow_two] at v
    constructor <;> linarith [ih.1,ih.2]

theorem square_composed_error (row : ℤ) (x y x' y' : ℂ) (M δ W : ℝ)
    (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ)| ≤ M)
    (S H V : ℂ⟦X⟧) (hW : 0 ≤ W) (sigma : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (hz : coeff 0 H = 0) (vz : coeff 0 V = 0) (eqH : derivative H = C (4 * Complex.I) * V)
    (eqV : derivative V = C (-Complex.I) * (C 1 + C 3 * H + C (3 / 2) * H ^ 2))
    (i j a b t : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖coeff t (S*subst V (xℂ^i*(squareVertical row x y)^j)) -
       ∑ l ∈ range (t+1), coeff t (S*V^l)*squareRawJet row x' y' i j l‖ ≤
      (8/7)*64^t*W*((5/4)^a*b*(4*(M+4))^b)*δ := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  rw [scaled_jet_subst _ _ _ vz, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ hW (by positivity) ((norm_nonneg _).trans dx)
  · intro l _
    exact scaled_power_coeff S V W hW sigma (fun n ↦ (square_parameter_mass H V hz vz eqH eqV
        (n+1)).2) l t
  · intro l _; exact square_raw_error row x y x' y' M δ hx hy hx' hy' dx dy hr i j a b l hi hj

/-- The cubic equation with the prescribed torsion value identifies the
integral series over every characteristic-zero parameter field. -/
theorem square_branch_unique {K : Type*} [Field K] [CharZero K] (T : K⟦X⟧)
    (hz : constantCoeff T = 0) (h : T * (1 - T) * (1 - 2 * T) = X ^ 2) :
    T = squareBranch.map (Int.castRingHom K) := by
  let U := squareBranch.map (Int.castRingHom K)
  have hu : constantCoeff U = 0 := by
    dsimp only [U]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom K)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  change U*(1-U)*(1-2*U) = X^2 at cubic
  let d := 1-3*(T+U)+2*(T^2+T*U+U^2)
  have hd : (T-U)*d = 0 := by dsimp [d]; linear_combination h-cubic
  have nz : d ≠ 0 := by
    intro z
    have v := congrArg (constantCoeff (R:=K)) z
    simp [d,hz,hu] at v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right nz)

theorem square_vertical_identification {K : Type*} [Field K] [CharZero K]
    (row : ℤ) (x y : K) (T B Z : K⟦X⟧) (hz : constantCoeff T = 0)
    (cubic : T * (1 - T) * (1 - 2 * T) = X ^ 2) (jac : (1 - 6 * T + 6 * T ^ 2) * B = 1)
    (rowValue : coeff 0 Z = -2 * (row : K) * x)
    (ode : derivative Z = -((1 - 2 * T + C y) * B)) :
    Z = squareVertical row x y := by
  obtain rfl := square_branch_unique T hz cubic
  have inv := congrArg (PowerSeries.map (Int.castRingHom K)) square_rate_inverse
  simp only [squareJacobian,map_mul,map_one,map_add,map_sub,map_ofNat,map_pow] at inv
  have hb : B = squareRate.map (Int.castRingHom K) := by
    apply mul_left_cancel₀ _ (jac.trans inv.symm)
    intro h; rw [h,zero_mul] at jac; exact zero_ne_one jac
  rw [hb] at ode
  apply series_eq_of_derivative _ (rowValue.trans (by simp [squareVertical]))
  rw [square_primitive_ode,ode]
  simp only [squareHorizontal,map_sub,map_one,map_mul,map_ofNat]

theorem square_distinct_rows {K : Type*} [Field K] [CharZero K] (x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (squareVertical row x y)) := by
  intro row row' he
  simp only [squareVertical,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi

end
end GammaMeasure
