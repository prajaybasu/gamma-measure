module
public import GammaHexHeight
public import GammaConversionEndpoint

/-! The height of the two polynomial charts evaluated at an algebraic number and a rational. -/
@[expose] public noncomputable section
namespace GammaMeasure
open NumberField Polynomial Real

def chartPair {K : Type*} [Field K] (square : Bool) (z v : K) : Fin 2 → K :=
  if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]

def chartDegree (square : Bool) : ℕ := if square then 4 else 3

theorem cleared_monomial_height {K : Type*} [Field K] [NumberField K]
    (z : K) (raw : Fin 2 → K) (D d : ℕ) (hD : 0 < D) (A : ℝ) (hA : 1 ≤ A)
    (c : Fin 2 → ℤ) (e : Fin 2 → ℕ) (he : ∀ i, e i ≤ d)
    (hsize : ∀ i, |(c i : ℝ)| ≤ A * (D : ℝ))
    (clr : ∀ i, (D : K) * raw i = (c i : K) * z ^ (e i)) :
    absAffLogHeight raw ≤ log D + log A + d*absAffLogHeight (fun _ : Unit => z) := by
  apply height_of_local_budgets _ _ D d A hD hA
  · intro v i
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    have dn : v (D : K) = D := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have cn : v (c i:K) = |(c i:ℝ)| := by
      rw [← InfinitePlace.norm_embedding_eq,map_intCast,Complex.norm_intCast]
    have eqn := congrArg (fun t => v t) (clr i)
    simp only [map_mul,map_pow,dn,cn] at eqn
    have bnd := mul_le_mul (hsize i) hpow (pow_nonneg (apply_nonneg v.val _) _) (by positivity)
    change v (raw i) ≤ A*B^d
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<D by exact_mod_cast hD)).mp
    calc _ = |(c i:ℝ)| * v z^e i := by linarith only [eqn]
         _ ≤ _ := bnd
         _ = _ := by ring
  · intro v i
    rw [clr,map_mul,map_pow]
    let B := ⨆ k, v (affineLift (fun _ : Unit => z) k)
    have hB : 1 ≤ B := one_le_iSup_affineLift v.val _
    have hz : v z ≤ B := apply_le_iSup_affineLift v.val (fun _ : Unit => z) ()
    have hpow := (pow_le_pow_left₀ (apply_nonneg v.val _) hz (e i)).trans (pow_le_pow_right₀ hB
        (he i))
    exact (mul_le_mul (finite_integer v _) hpow (pow_nonneg (apply_nonneg v.val _) _)
        zero_le_one).trans_eq (one_mul _)

theorem chart_pair_height {K : Type*} [Field K] [NumberField K] (square : Bool)
    (z : K) (a : ℤ) (q : ℕ) (hq : 0 < q) :
    absAffLogHeight (chartPair square z ((a:K)/q)) ≤
      rationalLogHeight a q + (chartDegree square:ℝ)*absAffLogHeight (fun _ : Unit => z)+10 := by
  let H := max |(a:ℝ)| (q:ℝ)
  let e : Fin 2 → ℕ := if square then ![3,4] else ![2,3]
  let c : Fin 2 → ℤ := if square then ![9*a,18*(q:ℤ)] else ![6*a,8*(q:ℤ)]
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hqK : (q:K)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have hH : (q:ℝ)≤H := le_max_right _ _
  have hH' : |(a:ℝ)|≤H := le_max_left _ _
  have hHp : 0<H := hqr.trans_le hH
  have hA : 1≤2*H/q := (le_div_iff₀ hqr).mpr (by linarith)
  have size (i : Fin 2) : |(c i:ℝ)| ≤ 2*H/q*((9*q:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*H/q*(9*q)=18*H by field_simp; ring]
    cases square <;> fin_cases i <;> simp [c,abs_mul,abs_of_nonneg hqr.le] <;> linarith
  have bound := cleared_monomial_height z (chartPair square z ((a:K)/q)) (9*q) (chartDegree square)
    (by omega) (2*H/q) hA c e (by intro i; cases square <;> fin_cases i <;> decide) size (by
        intro i; cases square <;> fin_cases i <;> simp [c,e,chartPair] <;> field_simp <;> ring)
  have sumlog : log ((9*q : ℕ):ℝ)+log (2*H/q)=log 18+log H := by
    rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by norm_num) hHp.ne']
    congr 1; push_cast; field_simp; ring
  have l18 : log 18 ≤ 10 := by
    have t := Real.log_le_log (by norm_num : (0:ℝ)<18) (by norm_num : (18:ℝ)≤2^5)
    rw [Real.log_pow] at t
    norm_num at t
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [sumlog] at bound
  change _ ≤ log H + _ + 10
  linarith

/-- Classical comparison between the Mahler measure of a primitive minimal
polynomial and the absolute height of its root. The common ambient field
retains the chosen complex embedding. -/
def RootHeightComparison : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0<Q.natDegree →
    Q.eval₂ (Int.castRingHom ℂ) z=0 →
    ∃ (F : IntermediateField ℚ ℂ) (_nf : NumberField F) (u : F),
      (u:ℂ)=z ∧ Module.finrank ℚ F ≤ Q.natDegree ∧
      (Q.natDegree:ℝ)*absAffLogHeight (fun _ : Unit => u) ≤
        log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)

/-- The degree-uniform separation supplied by Proposition 6 after choosing the
covering certificate row. Both the field degree and the height are explicit. -/
def PeriodPairSeparation (D : ℕ) (square : Bool) (x y K : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ D → 1000000 ≤ H → absAffLogHeight α ≤ H →
    exp (-(K*d*H)) ≤ max ‖((α 0: F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 1‖

theorem separation_from_period_pair_all (D : ℕ) (square : Bool) (x y m K : ℝ) (hK : 0 ≤ K)
    (compare : RootHeightComparison) (separate : PeriodPairSeparation D square x y K) :
    ∀ (a : ℤ) (q : ℕ), 0 < q → 1000000 ≤ rationalLogHeight a q →
      RootSeparation D square x y ((a : ℝ) / q) m (rationalLogHeight a q) K
        (chartDegree square) := by
  intro a q hq hH Q z hQ hd hD hM hz
  obtain ⟨F,nf,u,hu,dim,mass⟩ := compare Q z hQ hd hz
  let α := chartPair square u ((a:F)/q)
  let h := rationalLogHeight a q
  let b := absAffLogHeight (fun _ : Unit => u)
  let c : ℝ := chartDegree square
  have hb : 0≤b := by
    unfold b absAffLogHeight relAffLogHeight
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  have hc : 0≤c := Nat.cast_nonneg _
  have hα : absAffLogHeight α ≤ h+c*b+10 := chart_pair_height square u a q hq
  have hp := separate F α Q.natDegree (h+c*b+10) dim hD (by nlinarith [mul_nonneg hc hb]) hα
  have cmp : exp (-(K*Q.natDegree*(h+10)+c*K*log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      exp (-(K*Q.natDegree*(h+c*b+10))) := by
    apply Real.exp_le_exp.mpr
    change (Q.natDegree:ℝ)*b ≤ _ at mass
    nlinarith [mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  apply cmp.trans
  convert hp using 1
  cases square <;> simp [chartDistance,chartPair,α,hu] <;> norm_cast

theorem separation_from_period_pair (D : ℕ) (square : Bool) (x y m K : ℝ) (hK : 0 ≤ K)
    (compare : RootHeightComparison) (separate : PeriodPairSeparation D square x y K) :
    RationalRootSeparation D square x y m K (chartDegree square) :=
  fun a q _ ↦ separation_from_period_pair_all D square x y m K hK compare separate a q

end GammaMeasure
