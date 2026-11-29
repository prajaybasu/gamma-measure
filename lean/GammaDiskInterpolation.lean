module
public import GammaMeasure

@[expose] public section
namespace GammaMeasure
open Finset
open scoped ComplexConjugate Topology

/-!
# Disk Hermite interpolation bound (Lemma 5)

This module proves Lemma 5 (`lem:hermite`) of `paper/main.tex` in full complex
analytic generality: for any function `G : ℂ → ℂ` that is continuous on the
closed disk `‖z‖ ≤ R₁` and holomorphic on `‖z‖ < R₁`, its supremum on `‖z‖ ≤ R₀`
is bounded by

  `exp (-g * t₀) * M₁ + G₀ * J₀`,

where `M₁` bounds `‖G‖` on `‖z‖ = R₁`, `J₀` bounds the normalized Taylor jets
`‖G^(l)(z_s) / l!‖` for `l < t₀` at all nodes `z_s`, `g` is the Blaschke gain
(`eq:gain`), and

  `log G₀ = t₀ * (max (X R₀) (X R₁ - g) + S₁ / 2 + S₂ / 4) + log (2 * N * t₀^2)`

with the exact `2 * N * t₀^2` prefactor.

The proof uses `GammaMeasure.blaschke_log_lower`, `GammaMeasure.disk_second_moment`,
and `GammaMeasure.disk_product`, together with Cauchy's estimate on unit circles,
iterated `dslope` factorization of `(G - H_G) / B₁^{t₀}`, and the maximum modulus
principle on the concentric disks `R₁` and `R₀`.
-/

section DiskDefinitions

variable {ι : Type*}

/-- Normalized centroid modulus `μ₁ = |∑ z_s| / N`. -/
noncomputable def diskMu1 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  ‖∑ s ∈ I, nodes s‖ / (I.card : ℝ)

/-- Mean squared node modulus `μ₂ = (∑ |z_s|^2) / N`. -/
noncomputable def diskMu2 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  (∑ s ∈ I, ‖nodes s‖ ^ 2) / (I.card : ℝ)

/-- Second-moment upper envelope `V(R) = R^2 + μ₂ + 2 R μ₁`. -/
noncomputable def diskV (I : Finset ι) (nodes : ι → ℂ) (R : ℝ) : ℝ :=
  R ^ 2 + diskMu2 I nodes + 2 * R * diskMu1 I nodes

/-- Blaschke gain `g` from `(eq:gain)` in `paper/main.tex`. -/
noncomputable def diskGain (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ : ℝ) : ℝ :=
  let vstar := R₀ / R₁ ^ 2
  (I.card : ℝ) *
    (Real.log (R₁ / Real.sqrt (diskV I nodes R₀)) -
      vstar * diskMu1 I nodes -
      vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))

/-- Cardinal-polynomial exponent `X(R)` from `(eq:card)` in `paper/main.tex`. -/
noncomputable def diskCardX (I : Finset ι) (nodes : ι → ℂ) (rstar Lstar R : ℝ) : ℝ :=
  ((I.card : ℝ) - 1) / 2 *
      Real.log ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) +
    Real.log (R + rstar) - Lstar

/-- Hermite constant `G₀` from Lemma 5 in `paper/main.tex`, with the exact
`2 * N * t₀^2` prefactor. -/
noncomputable def diskG0 (I : Finset ι) (nodes : ι → ℂ)
    (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ) : ℝ :=
  (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) *
    Real.exp ((t₀ : ℝ) *
      (max (diskCardX I nodes rstar Lstar R₀)
          (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
        S₁ / 2 + S₂ / 4))

lemma log_diskG0 (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ)
    (hI : I.Nonempty) (ht₀ : 0 < t₀) :
    Real.log (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀) =
      (t₀ : ℝ) *
        (max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
          S₁ / 2 + S₂ / 4) +
      Real.log (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have ht : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  unfold diskG0
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, add_comm]

lemma diskMu1_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu1 I nodes := by
  unfold diskMu1; positivity

lemma diskMu2_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu2 I nodes := by
  unfold diskMu2
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

lemma diskV_pos (I : Finset ι) (nodes : ι → ℂ) {R : ℝ} (hR : 0 < R) :
    0 < diskV I nodes R := by
  unfold diskV
  have h1 : 0 ≤ diskMu1 I nodes := diskMu1_nonneg I nodes
  have h2 : 0 ≤ diskMu2 I nodes := diskMu2_nonneg I nodes
  nlinarith [sq_pos_of_pos hR]

lemma disk_sum_sq_le_card_mul_V (I : Finset ι) (hI : I.Nonempty) (nodes : ι → ℂ)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    ∑ s ∈ I, ‖z - nodes s‖ ^ 2 ≤ (I.card : ℝ) * diskV I nodes R := by
  have hN : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hI).ne'
  have hsm := disk_second_moment I nodes z
  rw [hz] at hsm
  refine hsm.trans_eq ?_
  unfold diskV diskMu1 diskMu2
  field_simp [hN]

end DiskDefinitions

section ElementaryAnalyticBounds

/-- Elementary logarithmic bound `-log(1 - u) ≤ u + u^2` on `[0, 1/2]`, deduced
from `GammaMeasure.blaschke_log_lower`. -/
lemma neg_log_one_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  have hbl := blaschke_log_lower (u : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]; linarith)
  have hnorm : ‖(u : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]
  have h1u : ‖(1 : ℂ) - (u : ℂ)‖ = 1 - u := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [Complex.ofReal_re, hnorm, h1u] at hbl
  have hden : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
  have hquad : u ^ 2 / (2 * (1 - u)) ≤ u ^ 2 :=
    div_le_self (sq_nonneg u) hden
  linarith

end ElementaryAnalyticBounds

section BlaschkeProduct

variable {ι : Type*}

/-- Single Blaschke factor `R₁ (z - a) / (R₁^2 - conj a * z)`. -/
noncomputable def blaschkeFactor (R₁ : ℝ) (a z : ℂ) : ℂ :=
  (R₁ : ℂ) * (z - a) / ((R₁ : ℂ) ^ 2 - conj a * z)

/-- Finite Blaschke product `B₁(z)` over the node set `I`. -/
noncomputable def blaschkeProd (I : Finset ι) (nodes : ι → ℂ) (R₁ : ℝ) (z : ℂ) : ℂ :=
  ∏ s ∈ I, blaschkeFactor R₁ (nodes s) z

lemma blaschkeDenom_ne_zero {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ ≤ R₁) :
    (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 := by
  intro h
  have heq : (R₁ : ℂ) ^ 2 = conj a * z := sub_eq_zero.mp h
  have hn := congrArg norm heq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁,
    norm_mul, Complex.norm_conj] at hn
  have hlt : ‖a‖ * ‖z‖ < R₁ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg z]
  linarith

lemma norm_blaschkeFactor_eq_one {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeFactor R₁ a z‖ = 1 := by
  unfold blaschkeFactor
  have hden_ne : (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 :=
    blaschkeDenom_ne_zero hR₁ ha hz.le
  have hsq : (R₁ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    rfl
  have hfac : (R₁ : ℂ) ^ 2 - conj a * z = z * conj (z - a) := by
    rw [hsq, map_sub]
    ring
  rw [norm_div, hfac, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁, hz]
  have hpos : R₁ * ‖z - a‖ ≠ 0 := by
    have hza : z - a ≠ 0 := by
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz
      linarith
    exact mul_ne_zero hR₁.ne' (norm_ne_zero_iff.mpr hza)
  exact div_self hpos

lemma norm_blaschkeProd_eq_one (I : Finset ι) (nodes : ι → ℂ) {R₁ : ℝ} {z : ℂ}
    (hR₁ : 0 < R₁) (hin : ∀ s ∈ I, ‖nodes s‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeProd I nodes R₁ z‖ = 1 := by
  unfold blaschkeProd
  rw [norm_prod]
  exact prod_eq_one fun s hs ↦ norm_blaschkeFactor_eq_one hR₁ (hin s hs) hz

lemma norm_blaschkeProd_le_exp_neg_gain (I : Finset ι) (nodes : ι → ℂ)
    {rstar R₀ R₁ : ℝ} (hI : I.Nonempty) (hr : 0 ≤ rstar) (hR₀ : rstar < R₀) (hR₁ : R₀ < R₁)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar) {z : ℂ} (hz : ‖z‖ = R₀) :
    ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) := by
  have hR₀pos : 0 < R₀ := hr.trans_lt hR₀
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hNpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hVpos : 0 < diskV I nodes R₀ := diskV_pos I nodes hR₀pos
  let vstar := R₀ / R₁ ^ 2
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  have hvr_lt : vstar * rstar < 1 := by
    dsimp [vstar]
    rw [div_mul_eq_mul_div, div_lt_one (pow_pos hR₁pos 2)]
    nlinarith
  have h1vr_pos : 0 < 1 - vstar * rstar := sub_pos.mpr hvr_lt
  let w : ι → ℂ := fun s ↦ conj (nodes s) * z / (R₁ : ℂ) ^ 2
  have hw_norm (s : ι) : ‖w s‖ = vstar * ‖nodes s‖ := by
    dsimp [w, vstar]
    rw [norm_div, norm_mul, Complex.norm_conj, hz, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    ring
  have hw_lt (s : ι) (hs : s ∈ I) : ‖w s‖ < 1 := by
    rw [hw_norm s]
    exact (mul_le_mul_of_nonneg_left (hin s hs) hvstar_pos.le).trans_lt hvr_lt
  have hfactor (s : ι) :
      blaschkeFactor R₁ (nodes s) z = ((z - nodes s) / (R₁ : ℂ)) / (1 - w s) := by
    unfold blaschkeFactor
    dsimp [w]
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    field_simp [hR₁c]
  have hprod_eq :
      ‖blaschkeProd I nodes R₁ z‖ =
        (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) := by
    unfold blaschkeProd
    simp_rw [hfactor]
    rw [norm_prod]
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    rw [prod_div_distrib, prod_div_distrib, prod_const, div_div]
  have hnum_le : ∏ s ∈ I, ‖z - nodes s‖ ≤ diskV I nodes R₀ ^ ((I.card : ℝ) / 2) :=
    disk_product I hI z nodes (diskV I nodes R₀) (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have h1w_pos (s : ι) (hs : s ∈ I) : 0 < ‖1 - w s‖ := by
    have hlt := hw_lt s hs
    have hne : (1 : ℂ) - w s ≠ 0 := by
      intro h0
      have : w s = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hlt
      exact lt_irrefl 1 hlt
    exact norm_pos_iff.mpr hne
  have hden_pos : 0 < ∏ s ∈ I, ‖1 - w s‖ := prod_pos fun s hs ↦ h1w_pos s hs
  have hden_log_lower :
      -(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) ≤
        Real.log (∏ s ∈ I, ‖1 - w s‖) := by
    rw [Real.log_prod fun s hs ↦ (h1w_pos s hs).ne']
    have hterm (s : ι) (hs : s ∈ I) :
        -(w s).re - vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) ≤
          Real.log ‖1 - w s‖ := by
      have hbl := blaschke_log_lower (w s) (hw_lt s hs)
      have hsub : 1 - vstar * rstar ≤ 1 - ‖w s‖ := by
        rw [hw_norm s]
        nlinarith [hin s hs]
      have hfrac : ‖w s‖ ^ 2 / (2 * (1 - ‖w s‖)) ≤
          vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) := by
        rw [hw_norm s] at hsub
        rw [hw_norm s, mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, sum_neg_distrib] at hsum
    have hre : ∑ s ∈ I, (w s).re ≤ (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
      have hsum_w : ∑ s ∈ I, w s = conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2) := by
        dsimp [w]
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        ring
      rw [← Complex.re_sum, hsum_w]
      calc
        (conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)).re
            ≤ ‖conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)‖ := Complex.re_le_norm _
        _ = ‖∑ s ∈ I, nodes s‖ * vstar := by
            rw [norm_mul, Complex.norm_conj, norm_div, hz, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
        _ = (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
            unfold diskMu1
            field_simp [hNpos.ne']
    have hsq_sum :
        ∑ s ∈ I, vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) =
          (I.card : ℝ) * (vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) := by
      unfold diskMu2
      rw [← sum_div, ← mul_sum]
      field_simp [hNpos.ne']
    linarith
  have hden_exp :
      Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))) ≤
        ∏ s ∈ I, ‖1 - w s‖ := by
    rw [← Real.exp_log hden_pos]
    exact Real.exp_le_exp.mpr hden_log_lower
  rw [hprod_eq]
  have hstep :
      (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) ≤
        diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
          (R₁ ^ I.card *
            Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
              vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by
    exact div_le_div₀ (by positivity) hnum_le
      (by positivity)
      (mul_le_mul_of_nonneg_left hden_exp (pow_nonneg hR₁pos.le _))
  refine hstep.trans_eq ?_
  have hrhs_pos : 0 < diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
      (R₁ ^ I.card *
        Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by positivity
  rw [← Real.exp_log hrhs_pos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hVpos,
    Real.log_mul (pow_ne_zero _ hR₁pos.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  unfold diskGain
  dsimp only [vstar]
  rw [Real.log_div hR₁pos.ne' (Real.sqrt_pos.mpr hVpos).ne', Real.log_sqrt hVpos.le]
  ring

end BlaschkeProduct

section CardinalPolynomials

variable {ι : Type*} [DecidableEq ι]

/-- Lagrange polynomial `A_{w₀}(z) = ∏_{s ≠ w₀} (z - z_s) / (z_0 - z_s)`. -/
noncomputable def lagrangePoly (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (z : ℂ) : ℂ :=
  ∏ s ∈ I.erase w₀, (z - nodes s) / (nodes w₀ - nodes s)

/-- Reciprocal `t₀`-th power of `A_{w₀}` shifted to `z₀`:
`ψ_{w₀}(ζ) = A_{w₀}(z₀ + ζ)^{-t₀}`. -/
noncomputable def lagrangeInvPow (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ) (ζ : ℂ) : ℂ :=
  (lagrangePoly I nodes w₀ (nodes w₀ + ζ))⁻¹ ^ t₀

/-- Normalized Taylor coefficients of `A_{w₀}(z₀ + ζ)^{-t₀}` at `ζ = 0`. -/
noncomputable def cardinalCoeff (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ l : ℕ) : ℂ :=
  iteratedDeriv l (lagrangeInvPow I nodes w₀ t₀) 0 / (l.factorial : ℂ)

/-- Hermite cardinal polynomial for the normalized jet `(w₀, t)` (`t < t₀`). -/
noncomputable def hermiteCardinal (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ)
    (z : ℂ) : ℂ :=
  lagrangePoly I nodes w₀ z ^ t₀ * (z - nodes w₀) ^ t *
    ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l

/-- Full Hermite interpolant `H_G(z)` of `G` through order `t₀ - 1` on `I`. -/
noncomputable def hermiteInterpolant (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ)
    (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w₀ ∈ I, ∑ t ∈ range t₀,
    (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
      hermiteCardinal I nodes w₀ t₀ t z

private lemma differentiable_finset_prod {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

private lemma differentiable_finset_sum {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

lemma lagrangePoly_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) :
    Differentiable ℂ (lagrangePoly I nodes w₀) := by
  unfold lagrangePoly
  exact differentiable_finset_prod _ _ fun s _ ↦
    (differentiable_id.sub (differentiable_const _)).div_const _

lemma hermiteCardinal_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ) :
    Differentiable ℂ (hermiteCardinal I nodes w₀ t₀ t) := by
  unfold hermiteCardinal
  refine (((lagrangePoly_differentiable I nodes w₀).pow t₀).mul
    ((differentiable_id.sub (differentiable_const _)).pow t)).mul ?_
  exact differentiable_finset_sum _ _ fun l _ ↦
    (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)

lemma hermiteInterpolant_differentiable (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ) (G : ℂ → ℂ) :
    Differentiable ℂ (hermiteInterpolant I nodes t₀ G) := by
  unfold hermiteInterpolant
  exact differentiable_finset_sum _ _ fun w₀ _ ↦
    differentiable_finset_sum _ _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀ t)

lemma norm_lagrangePoly_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {rstar Lstar R : ℝ} (hN : 2 ≤ I.card) (hw₀ : w₀ ∈ I) (hr : 0 ≤ rstar) (hR : 0 < R)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖lagrangePoly I nodes w₀ z‖ ≤ Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar) := by
  have hI : I.Nonempty := ⟨w₀, hw₀⟩
  have hcard_erase : (I.erase w₀).card = I.card - 1 := card_erase_of_mem hw₀
  have hcard_pos : 0 < (I.erase w₀).card := by omega
  have hI' : (I.erase w₀).Nonempty := card_pos.mp hcard_pos
  have hN1_pos : (0 : ℝ) < (I.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hcard_cast : ((I.erase w₀).card : ℝ) = (I.card : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
  have hVpos : 0 < diskV I nodes R := diskV_pos I nodes hR
  have hNpos : (0 : ℝ) < I.card := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hsum_erase :
      ∑ s ∈ I.erase w₀, ‖z - nodes s‖ ^ 2 ≤
        ((I.erase w₀).card : ℝ) * ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) := by
    rw [hcard_cast, mul_div_cancel₀ _ hN1_pos.ne']
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset w₀ I) fun _ _ _ ↦ sq_nonneg _).trans
      (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have hnum_le :
      ∏ s ∈ I.erase w₀, ‖z - nodes s‖ ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) := by
    have hdp := disk_product (I.erase w₀) hI' z nodes
      ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) hsum_erase
    rwa [hcard_cast] at hdp
  have hdiff_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < ‖nodes w₀ - nodes s‖ :=
    lt_of_lt_of_le (by norm_num) (hsep s hs)
  have hden_pos : 0 < ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ :=
    prod_pos fun s hs ↦ hdiff_pos s hs
  have hden_lower : Real.exp Lstar ≤ ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ := by
    rw [← Real.exp_log hden_pos, Real.log_prod fun s hs ↦ (hdiff_pos s hs).ne']
    exact Real.exp_le_exp.mpr hL
  unfold lagrangePoly
  rw [norm_prod]
  simp_rw [norm_div]
  rw [prod_div_distrib]
  have hquot :
      (∏ s ∈ I.erase w₀, ‖z - nodes s‖) / (∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖) ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) /
          Real.exp Lstar :=
    div_le_div₀ (by positivity) hnum_le (Real.exp_pos _) hden_lower
  refine hquot.trans_eq ?_
  have hRr_pos : 0 < R + rstar := by linarith
  have hbase_pos : 0 < (I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1) := by positivity
  unfold diskCardX
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hRr_pos,
    Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _)]
  field_simp [hRr_pos.ne']

lemma lagrangePoly_shift_ne_zero (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 := by
  unfold lagrangePoly
  rw [prod_ne_zero_iff]
  intro s hs
  have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
  have hden : nodes w₀ - nodes s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h2; linarith
  have hnum : nodes w₀ + ζ - nodes s ≠ 0 := by
    intro h0
    have heq : nodes w₀ - nodes s = -ζ := by
      have : (nodes w₀ - nodes s) + ζ = 0 := by
        simpa only [add_sub_right_comm] using h0
      exact eq_neg_of_add_eq_zero_left this
    rw [heq, norm_neg] at h2
    linarith
  exact div_ne_zero hnum hden

lemma lagrangeInvPow_differentiableOn (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    DifferentiableOn ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 2) := by
  intro ζ hζ
  have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
    lagrangePoly_shift_ne_zero I nodes hsep hnorm
  have hd : DifferentiableAt ℂ (fun ξ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ξ)) ζ :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).differentiableAt
  exact ((hd.inv hne).pow t₀).differentiableWithinAt

lemma norm_lagrangeInvPow_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold lagrangeInvPow lagrangePoly
  rw [norm_pow, norm_inv, norm_prod]
  have hfactor (s : ι) (hs : s ∈ I.erase w₀) :
      1 - ‖nodes w₀ - nodes s‖⁻¹ ≤ ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hne : nodes w₀ - nodes s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h2; linarith
    have heq : (nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s) =
        1 + ζ / (nodes w₀ - nodes s) := by
      field_simp [hne]; ring
    rw [heq]
    have htri : 1 - ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖(1 : ℂ) + ζ / (nodes w₀ - nodes s)‖ := by
      have h1 := norm_add_le ((1 : ℂ) + ζ / (nodes w₀ - nodes s)) (-(ζ / (nodes w₀ - nodes s)))
      rw [add_neg_cancel_right, norm_one, norm_neg] at h1
      linarith
    have hdiv : ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖nodes w₀ - nodes s‖⁻¹ := by
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hζ
    linarith
  have hu_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < 1 - ‖nodes w₀ - nodes s‖⁻¹ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
    linarith
  have hprod_ge :
      ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
        ∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ :=
    prod_le_prod₀ (fun s hs ↦ (hu_pos s hs).le) hfactor
  have hprod_pos : 0 < ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) :=
    prod_pos hu_pos
  have hlog_bound :
      -Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹)) ≤ S₁ / 2 + S₂ / 4 := by
    rw [Real.log_prod fun s hs ↦ (hu_pos s hs).ne', ← sum_neg_distrib]
    have hterm (s : ι) (hs : s ∈ I.erase w₀) :
        -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
          ‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := by
      have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
      have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
        inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
      exact neg_log_one_sub_le (inv_nonneg.mpr (norm_nonneg _)) hhalf
    calc
      ∑ s ∈ I.erase w₀, -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹)
          ≤ ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2) :=
            sum_le_sum hterm
      _ = (∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹) +
            ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := sum_add_distrib
      _ ≤ S₁ / 2 + S₂ / 4 := add_le_add hS₁ hS₂
  have hinv_le :
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹ ≤
        Real.exp (S₁ / 2 + S₂ / 4) := by
    calc
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹
          ≤ (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))⁻¹ :=
            inv_anti₀ hprod_pos hprod_ge
      _ = Real.exp (-Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))) := by
            rw [Real.exp_neg, Real.exp_log hprod_pos]
      _ ≤ Real.exp (S₁ / 2 + S₂ / 4) := Real.exp_le_exp.mpr hlog_bound
  calc
    ((∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹) ^ t₀
        ≤ (Real.exp (S₁ / 2 + S₂ / 4)) ^ t₀ :=
          pow_le_pow_left₀ (inv_nonneg.mpr (prod_nonneg fun _ _ ↦ norm_nonneg _)) hinv_le t₀
    _ = Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by rw [← Real.exp_natCast_mul]

lemma norm_cardinalCoeff_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ l : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4) :
    ‖cardinalCoeff I nodes w₀ t₀ l‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold cardinalCoeff
  have hdiff : DiffContOnCl ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 1) := by
    have hd2 := lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
    refine ⟨hd2.mono (Metric.ball_subset_ball (by norm_num)), ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hd2.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hsphere (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
      ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
    have h1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    exact norm_lagrangeInvPow_le I nodes t₀ hsep hS₁ hS₂ h1.le
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l
    (by norm_num : (0 : ℝ) < 1) hdiff hsphere
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using hbound

lemma norm_hermiteInterpolant_le (I : Finset ι) (nodes : ι → ℂ)
    {rstar Lstar S₁ S₂ R J₀ : ℝ} {t₀ : ℕ}
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR : 0 < R) (hRr1 : 1 ≤ R + rstar) (hJ₀ : 0 ≤ J₀)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖hermiteInterpolant I nodes t₀ G z‖ ≤
      (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
        Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
  have hRr_pos : 0 < R + rstar := by linarith
  have hcard_bound (w₀ : ι) (hw₀ : w₀ ∈ I) (t : ℕ) (ht : t < t₀) :
      ‖hermiteCardinal I nodes w₀ t₀ t z‖ ≤
        (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
    unfold hermiteCardinal
    have hA := norm_lagrangePoly_le I nodes hN hw₀ hr hR (hsep w₀ hw₀) (hL w₀ hw₀) hz
    have hzw : ‖z - nodes w₀‖ ≤ R + rstar := by
      calc
        ‖z - nodes w₀‖ ≤ ‖z‖ + ‖nodes w₀‖ := norm_sub_le _ _
        _ ≤ R + rstar := by rw [hz]; linarith [hin w₀ hw₀]
    have hsum_inner :
        ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖ ≤
          (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (l : ℕ) (hl : l ∈ range (t₀ - t)) :
          ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖ ≤
            (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
        have hlt : t + l < t₀ := by
          have := mem_range.mp hl
          omega
        rw [show (z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l) =
            (z - nodes w₀) ^ (t + l) * cardinalCoeff I nodes w₀ t₀ l by rw [pow_add]; ring,
          norm_mul, norm_pow]
        have hpow : ‖z - nodes w₀‖ ^ (t + l) ≤ (R + rstar) ^ t₀ :=
          (pow_le_pow_left₀ (norm_nonneg _) hzw (t + l)).trans
            (pow_le_pow_right₀ hRr1 hlt.le)
        exact mul_le_mul hpow
          (norm_cardinalCoeff_le I nodes t₀ l (hsep w₀ hw₀) (hS₁ w₀ hw₀) (hS₂ w₀ hw₀))
          (norm_nonneg _) (pow_nonneg hRr_pos.le _)
      calc
        ∑ l ∈ range (t₀ - t),
            ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖
            ≤ ∑ _l ∈ range (t₀ - t),
                (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := sum_le_sum hterm
        _ = ((t₀ - t : ℕ) : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              simp
        _ ≤ (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              gcongr
              exact Nat.sub_le t₀ t
    rw [mul_assoc, norm_mul, norm_pow]
    have hApow : ‖lagrangePoly I nodes w₀ z‖ ^ t₀ ≤
        Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
      calc
        ‖lagrangePoly I nodes w₀ z‖ ^ t₀
            ≤ (Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar)) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hA t₀
        _ = Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
              rw [div_pow, ← Real.exp_natCast_mul]
    calc
      ‖lagrangePoly I nodes w₀ z‖ ^ t₀ *
          ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖
          ≤ (Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀) *
              ((t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)))) :=
            mul_le_mul hApow hsum_inner (norm_nonneg _) (by positivity)
      _ = (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
            have hne : (R + rstar) ^ t₀ ≠ 0 := pow_ne_zero t₀ hRr_pos.ne'
            rw [show (t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4) =
                (t₀ : ℝ) * diskCardX I nodes rstar Lstar R + (t₀ : ℝ) * (S₁ / 2 + S₂ / 4) by ring,
              Real.exp_add]
            field_simp [hne]
  unfold hermiteInterpolant
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ w₀ ∈ I, ‖∑ t ∈ range t₀,
        (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) * hermiteCardinal I nodes w₀ t₀ t z‖
        ≤ ∑ w₀ ∈ I, ∑ t ∈ range t₀,
            J₀ * ((t₀ : ℝ) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4))) := by
          refine sum_le_sum fun w₀ hw₀ ↦ (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hJets w₀ hw₀ t (mem_range.mp ht))
            (hcard_bound w₀ hw₀ t (mem_range.mp ht)) (norm_nonneg _) hJ₀
    _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring

end CardinalPolynomials

section JetMatching

variable {ι : Type*} [DecidableEq ι]

lemma iteratedDeriv_pow_sub_at_self (k m : ℕ) (a : ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m) a = if k = m then (m.factorial : ℂ) else 0 := by
  have h := congrFun (iteratedDeriv_comp_sub_const k (fun z : ℂ ↦ z ^ m) a) a
  rw [sub_self, iteratedDeriv_fun_pow_zero] at h
  rw [h]
  split_ifs <;> simp

lemma iteratedDeriv_pow_sub_mul_eq_zero {k m : ℕ} {a : ℂ} {q : ℂ → ℂ}
    (hq : ContDiffAt ℂ k q a) (hkm : k < m) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * q z) a = 0 := by
  have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) a :=
    ((contDiff_id.sub contDiff_const).pow m).contDiffAt
  rw [iteratedDeriv_fun_mul hp hq]
  refine sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hne : i ≠ m := ne_of_lt (hik.trans_lt hkm)
  rw [iteratedDeriv_pow_sub_at_self, ite_eq_right hne, mul_zero, zero_mul]

lemma iteratedDeriv_pow_sub_mul_self {n : ℕ} {a : ℂ} {g : ℂ → ℂ}
    (hg : ContDiffAt ℂ n g a) :
    iteratedDeriv n (fun z : ℂ ↦ (z - a) ^ n * g z) a = (n.factorial : ℂ) * g a := by
  have hp : ContDiffAt ℂ n (fun z : ℂ ↦ (z - a) ^ n) a :=
    ((contDiff_id.sub contDiff_const).pow n).contDiffAt
  rw [iteratedDeriv_fun_mul hp hg]
  rw [sum_eq_single n]
  · simp [iteratedDeriv_pow_sub_at_self]
  · intro i hi hne
    rw [iteratedDeriv_pow_sub_at_self, ite_eq_right hne, mul_zero, zero_mul]
  · intro hn
    exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn

lemma iteratedDeriv_hermiteCardinal_ne (I : Finset ι) (nodes : ι → ℂ) {w₀ s : ι}
    {t₀ t k : ℕ} (hs : s ∈ I) (hne : s ≠ w₀) (hk : k < t₀) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes s) = 0 := by
  have hsmem : s ∈ I.erase w₀ := mem_erase.mpr ⟨hne, hs⟩
  let Q : ℂ → ℂ := fun z ↦
    ((nodes w₀ - nodes s)⁻¹ *
        ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ *
      (z - nodes w₀) ^ t *
      ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l
  have hQdiff : Differentiable ℂ Q := by
    dsimp [Q]
    refine (((((differentiable_const _).mul
      (differentiable_finset_prod _ _ fun u _ ↦
        (differentiable_id.sub (differentiable_const _)).div_const _)).pow t₀).mul
      ((differentiable_id.sub (differentiable_const _)).pow t)).mul
      (differentiable_finset_sum _ _ fun l _ ↦
        (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)))
  have hQcont : ContDiffAt ℂ k Q (nodes s) :=
    (hQdiff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have heq : hermiteCardinal I nodes w₀ t₀ t = fun z ↦ (z - nodes s) ^ t₀ * Q z := by
    funext z
    unfold hermiteCardinal lagrangePoly
    rw [← mul_prod_erase (I.erase w₀) _ hsmem]
    dsimp [Q]
    have hfac :
        ((z - nodes s) / (nodes w₀ - nodes s) *
            ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ =
          (z - nodes s) ^ t₀ *
            ((nodes w₀ - nodes s)⁻¹ *
              ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hfac]
    ring
  rw [heq]
  exact iteratedDeriv_pow_sub_mul_eq_zero hQcont hk

lemma iteratedDeriv_hermiteCardinal_self (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {t₀ t k : ℕ} (ht : t < t₀) (hk : k < t₀)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀) =
      if k = t then (t.factorial : ℂ) else 0 := by
  have hshift := congrFun
    (iteratedDeriv_comp_const_add k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀)) 0
  rw [add_zero] at hshift
  rw [← hshift]
  let f : ℂ → ℂ := fun ζ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ζ) ^ t₀
  let ψ : ℂ → ℂ := lagrangeInvPow I nodes w₀ t₀
  let T : ℂ → ℂ := fun ζ ↦ ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * ζ ^ l
  have hf_diff : Differentiable ℂ f :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).pow t₀
  have hf_cont : ContDiffAt ℂ k f 0 :=
    (hf_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hψ_diffOn : DifferentiableOn ℂ ψ (Metric.ball 0 2) :=
    lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
  have hψ_cont (n : ℕ) : ContDiffAt ℂ n ψ 0 :=
    (hψ_diffOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hT_diff : Differentiable ℂ T :=
    differentiable_finset_sum _ _ fun l _ ↦ (differentiable_const _).mul (differentiable_id.pow l)
  have hT_cont (n : ℕ) : ContDiffAt ℂ n T 0 :=
    (hT_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hT_deriv (m : ℕ) (hm : m < t₀ - t) :
      iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 = 0 := by
    have hsub : iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 =
        iteratedDeriv m T 0 - iteratedDeriv m ψ 0 :=
      iteratedDeriv_fun_sub (hT_cont m) (hψ_cont m)
    rw [hsub]
    have hTm : iteratedDeriv m T 0 = iteratedDeriv m ψ 0 := by
      dsimp [T]
      rw [iteratedDeriv_fun_sum fun l _ ↦
        (contDiff_const.mul (contDiff_id.pow l)).contDiffAt]
      rw [sum_eq_single m]
      · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
        unfold cardinalCoeff
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        exact div_mul_cancel₀ _ hfac
      · intro l _ hne
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ite_eq_right hne.symm,
          Nat.cast_zero, mul_zero]
      · intro hm'
        exact absurd (mem_range.mpr hm) hm'
    rw [hTm, sub_self]
  have hev : (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ ↦ f ζ * (ζ ^ t * (T ζ - ψ ζ))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))]
      with ζ hζ
    have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
      lagrangePoly_shift_ne_zero I nodes hsep hnorm
    have hfψ : f ζ * ψ ζ = 1 := by
      dsimp [f, ψ, lagrangeInvPow]
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    unfold hermiteCardinal
    simp only [add_sub_cancel_left]
    calc
      f ζ * ζ ^ t * T ζ - ζ ^ t
          = f ζ * ζ ^ t * T ζ - (f ζ * ψ ζ) * ζ ^ t := by rw [hfψ, one_mul]
      _ = f ζ * (ζ ^ t * (T ζ - ψ ζ)) := by ring
  have hpow_cont (n : ℕ) : ContDiffAt ℂ n (fun ζ : ℂ ↦ ζ ^ t) 0 :=
    (contDiff_id.pow t).contDiffAt
  have hdiff_zero :
      iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) 0 = 0 := by
    rw [hev.iteratedDeriv_eq k]
    have hprod_cont : ContDiffAt ℂ k (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 :=
      (hpow_cont k).mul ((hT_cont k).sub (hψ_cont k))
    rw [iteratedDeriv_fun_mul hf_cont hprod_cont]
    refine sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmid : iteratedDeriv (k - i) (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 = 0 := by
      rw [iteratedDeriv_fun_mul (hpow_cont (k - i)) ((hT_cont (k - i)).sub (hψ_cont (k - i)))]
      refine sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hjt : j = t
      · subst hjt
        have hm : k - i - j < t₀ - j := by omega
        rw [hT_deriv (k - i - j) hm, mul_zero]
      · rw [iteratedDeriv_fun_pow_zero, ite_eq_right hjt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hmid, mul_zero]
  have hH_cont : ContDiffAt ℂ k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 :=
    (((hermiteCardinal_differentiable I nodes w₀ t₀ t).comp
      ((differentiable_const _).add differentiable_id)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hsub := iteratedDeriv_fun_sub hH_cont (hpow_cont k)
  rw [hdiff_zero] at hsub
  have heq : iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 =
      iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ t) 0 := sub_eq_zero.mp hsub.symm
  rw [heq, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

lemma iteratedDeriv_sub_hermiteInterpolant_eq_zero (I : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} {t₀ : ℕ}
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    {s : ι} (hs : s ∈ I) (hs_in : nodes s ∈ Metric.ball 0 R₁) {k : ℕ} (hk : k < t₀) :
    iteratedDeriv k (fun z ↦ G z - hermiteInterpolant I nodes t₀ G z) (nodes s) = 0 := by
  have hG_cont : ContDiffAt ℂ k G (nodes s) :=
    (hG.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds hs_in)
  have hH_cont : ContDiffAt ℂ k (hermiteInterpolant I nodes t₀ G) (nodes s) :=
    ((hermiteInterpolant_differentiable I nodes t₀ G).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  rw [iteratedDeriv_fun_sub hG_cont hH_cont]
  have hterm_cont (w₀ : ι) (t : ℕ) :
      ContDiffAt ℂ k
        (fun z ↦ (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
          hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    (((differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
        t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hinner_cont (w₀ : ι) :
      ContDiffAt ℂ k
        (fun z ↦ ∑ t ∈ range t₀,
          (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
            hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    ((differentiable_finset_sum (range t₀) _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
          t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hH_val : iteratedDeriv k (hermiteInterpolant I nodes t₀ G) (nodes s) =
      iteratedDeriv k G (nodes s) := by
    unfold hermiteInterpolant
    rw [iteratedDeriv_fun_sum fun w₀ _ ↦ hinner_cont w₀]
    rw [sum_eq_single s]
    · rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont s t]
      rw [sum_eq_single k]
      · rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes hk hk (hsep s hs), ite_eq_left rfl]
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact div_mul_cancel₀ _ hfac
      · intro t ht hne
        simp [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes (mem_range.mp ht) hk (hsep s hs),
          ite_eq_right hne.symm]
      · intro hk'
        exact absurd (mem_range.mpr hk) hk'
    · intro w₀ _ hne
      rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont w₀ t]
      refine sum_eq_zero fun t _ ↦ ?_
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_hermiteCardinal_ne I nodes hs hne.symm hk, mul_zero]
    · intro hs'
      exact absurd hs hs'
  rw [hH_val, sub_self]

end JetMatching

section DivisionAndMaxModulus

lemma diffContOnCl_dslope_ball {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁) :
    DiffContOnCl ℂ (dslope f a) (Metric.ball 0 R₁) := by
  have hnhds : Metric.ball (0 : ℂ) R₁ ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha
  have hcl_nhds : closure (Metric.ball (0 : ℂ) R₁) ∈ 𝓝 a :=
    Filter.mem_of_superset hnhds subset_closure
  refine ⟨(Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn, ?_⟩
  exact (continuousOn_dslope hcl_nhds).mpr
    ⟨hf.continuousOn, hf.differentiableOn.differentiableAt hnhds⟩

lemma factor_out_single_node {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ} (t₀ : ℕ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁)
    (hzero : ∀ k < t₀, iteratedDeriv k f a = 0) :
    ∃ q : ℂ → ℂ, DiffContOnCl ℂ q (Metric.ball 0 R₁) ∧ ∀ z, f z = (z - a) ^ t₀ * q z := by
  induction t₀ with
  | zero =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hfq⟩ := ih (fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk))
    have hq_cont : ContDiffAt ℂ n q a :=
      (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds ha)
    have hqa : q a = 0 := by
      have hn : iteratedDeriv n f a = 0 := hzero n (Nat.lt_succ_self n)
      have heq : f = fun z ↦ (z - a) ^ n * q z := funext hfq
      rw [heq, iteratedDeriv_pow_sub_mul_self hq_cont] at hn
      exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    refine ⟨dslope q a, diffContOnCl_dslope_ball hq ha, fun z ↦ ?_⟩
    have hd : (z - a) * dslope q a z = q z := by
      simpa [smul_eq_mul, hqa] using sub_smul_dslope q a z
    rw [hfq z, pow_succ, mul_assoc, hd]

lemma iteratedDeriv_eq_zero_of_mul_pow_ne {m : ℕ} {a b : ℂ} {g : ℂ → ℂ}
    (hne : b ≠ a) {n : ℕ}
    (hg : ∀ k < n, ContDiffAt ℂ k g b)
    (hzero : ∀ k < n, iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * g z) b = 0) :
    ∀ k < n, iteratedDeriv k g b = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) b :=
      ((contDiff_id.sub contDiff_const).pow m).contDiffAt
    have h0 := hzero k hk
    rw [iteratedDeriv_fun_mul hp (hg k hk)] at h0
    rw [sum_eq_single 0] at h0
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hne))
    · intro i hi hi0
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hlt : k - i < k := Nat.sub_lt_self (Nat.pos_of_ne_zero hi0) hik
      rw [ih (k - i) hlt (hlt.trans hk), mul_zero]
    · intro h0'
      exact absurd (mem_range.mpr (Nat.succ_pos k)) h0'

lemma factor_out_nodes {ι : Type*} (S : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} (t₀ : ℕ) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁))
    (hin : ∀ s ∈ S, nodes s ∈ Metric.ball 0 R₁)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, nodes a = nodes b → a = b)
    (hzero : ∀ s ∈ S, ∀ k < t₀, iteratedDeriv k f (nodes s) = 0) :
    ∃ Q : ℂ → ℂ, DiffContOnCl ℂ Q (Metric.ball 0 R₁) ∧
      ∀ z, f z = (∏ s ∈ S, (z - nodes s) ^ t₀) * Q z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hfq⟩ := factor_out_single_node t₀ hf (hin a (mem_insert_self a S))
      (hzero a (mem_insert_self a S))
    have hq_zero (s : ι) (hs : s ∈ S) : ∀ k < t₀, iteratedDeriv k q (nodes s) = 0 := by
      have hne : nodes s ≠ nodes a := by
        intro heq
        exact ha (hinj s (mem_insert_of_mem hs) a (mem_insert_self a S) heq ▸ hs)
      have hqs_in : nodes s ∈ Metric.ball 0 R₁ := hin s (mem_insert_of_mem hs)
      refine iteratedDeriv_eq_zero_of_mul_pow_ne (m := t₀) hne
        (fun k _ ↦ (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
          (Metric.isOpen_ball.mem_nhds hqs_in))
        (fun k hk ↦ ?_)
      have heq : (fun z ↦ (z - nodes a) ^ t₀ * q z) = f := (funext hfq).symm
      rw [heq]
      exact hzero s (mem_insert_of_mem hs) k hk
    obtain ⟨Q, hQ, hqQ⟩ := ih hq
      (fun s hs ↦ hin s (mem_insert_of_mem hs))
      (fun x hx y hy ↦ hinj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      hq_zero
    refine ⟨Q, hQ, fun z ↦ ?_⟩
    rw [prod_insert ha, mul_assoc, ← hqQ z, hfq z]

/-- **Lemma 5 (`lem:hermite`)**: Hermite interpolation bound on concentric disks
`R₀ < R₁`, with the exact Blaschke gain `diskGain` and the exact Hermite constant
`diskG0` (including the `2 * N * t₀^2` prefactor). -/
theorem disk_interpolation_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar)
    (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁) (hJ₀ : 0 ≤ J₀)
    (hinDisk : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    (hOuter : ∀ z : ℂ, ‖z‖ = R₁ → ‖G z‖ ≤ M₁)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀) :
    ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
  have hI : I.Nonempty := card_pos.mp (by omega)
  have hR₀pos : 0 < R₀ := by linarith
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hRr₀ : 1 ≤ R₀ + rstar := by linarith
  have hRr₁ : 1 ≤ R₁ + rstar := by linarith
  have hin_ball (s : ι) (hs : s ∈ I) : nodes s ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hinDisk s hs]
  have hinj (a : ι) (ha : a ∈ I) (b : ι) (hb : b ∈ I) (heq : nodes a = nodes b) : a = b := by
    by_contra hne
    have h2 := hsep a ha b (mem_erase.mpr ⟨Ne.symm hne, hb⟩)
    rw [heq, sub_self, norm_zero] at h2
    linarith
  let H : ℂ → ℂ := hermiteInterpolant I nodes t₀ G
  have hH_diff : Differentiable ℂ H := hermiteInterpolant_differentiable I nodes t₀ G
  have hsub_diff : DiffContOnCl ℂ (fun z ↦ G z - H z) (Metric.ball 0 R₁) :=
    hG.sub hH_diff.diffContOnCl
  have hsub_zero (s : ι) (hs : s ∈ I) (k : ℕ) (hk : k < t₀) :
      iteratedDeriv k (fun z ↦ G z - H z) (nodes s) = 0 :=
    iteratedDeriv_sub_hermiteInterpolant_eq_zero I nodes hsep G hG hs (hin_ball s hs) hk
  obtain ⟨Q, hQ, hGQ⟩ := factor_out_nodes I nodes t₀ hsub_diff hin_ball hinj hsub_zero
  let D : ℂ → ℂ := fun z ↦ ∏ s ∈ I, (((R₁ : ℂ) ^ 2 - conj (nodes s) * z) / (R₁ : ℂ)) ^ t₀
  have hD_diff : Differentiable ℂ D :=
    differentiable_finset_prod I _ fun s _ ↦
      (((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).div_const
          _).pow t₀
  let Φ : ℂ → ℂ := fun z ↦ Q z * D z
  have hΦ_diff : DiffContOnCl ℂ Φ (Metric.ball 0 R₁) :=
    ⟨hQ.differentiableOn.mul hD_diff.differentiableOn,
      hQ.continuousOn.mul hD_diff.continuous.continuousOn⟩
  have hBΦ (z : ℂ) (hz : ‖z‖ ≤ R₁) :
      G z - H z = blaschkeProd I nodes R₁ z ^ t₀ * Φ z := by
    rw [hGQ z]
    dsimp [Φ, D]
    unfold blaschkeProd blaschkeFactor
    rw [← prod_pow, mul_comm (Q z), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun s hs ↦ ?_
    have hden_ne : (R₁ : ℂ) ^ 2 - conj (nodes s) * z ≠ 0 :=
      blaschkeDenom_ne_zero hR₁pos (by linarith [hinDisk s hs]) hz
    have hden_ne' : (R₁ : ℂ) ^ 2 - z * conj (nodes s) ≠ 0 := by
      simpa only [mul_comm] using hden_ne
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    rw [← mul_pow]
    congr 1
    field_simp [hden_ne, hden_ne', hR₁c]
  let MH0 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
  let MH1 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀
  have hΦ_frontier (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₁)) :
      ‖Φ z‖ ≤ M₁ + MH1 := by
    rw [frontier_ball (0 : ℂ) hR₁pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB1 : ‖blaschkeProd I nodes R₁ z‖ = 1 :=
      norm_blaschkeProd_eq_one I nodes hR₁pos (fun s hs ↦ by linarith [hinDisk s hs]) hz
    have hEq := hBΦ z hz.le
    have hnorm : ‖G z - H z‖ = ‖Φ z‖ := by
      rw [hEq, norm_mul, norm_pow, hB1, one_pow, one_mul]
    rw [← hnorm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hOuter z hz)
        (norm_hermiteInterpolant_le I nodes hN hr hR₁pos hRr₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G
            hJets hz))
  have hΦ_ball (z : ℂ) (hz : ‖z‖ ≤ R₁) : ‖Φ z‖ ≤ M₁ + MH1 := by
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₁) := by
      rw [closure_ball (0 : ℂ) hR₁pos.ne', Metric.mem_closedBall, dist_zero_right]
      exact hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hΦ_diff
        hΦ_frontier hcl
  have hG_sphere0 (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₀)) :
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
    rw [frontier_ball (0 : ℂ) hR₀pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB0 : ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) :=
      norm_blaschkeProd_le_exp_neg_gain I nodes hI hr (by linarith) hR₁ hinDisk hz
    have hB0pow : ‖blaschkeProd I nodes R₁ z‖ ^ t₀ ≤
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
      calc
        ‖blaschkeProd I nodes R₁ z‖ ^ t₀
            ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hB0 t₀
        _ = Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
              rw [← Real.exp_natCast_mul, mul_comm]
    have hH0 : ‖H z‖ ≤ MH0 :=
      norm_hermiteInterpolant_le I nodes hN hr hR₀pos hRr₀ hJ₀ hinDisk hsep hL hS₁ hS₂ G hJets hz
    have hΦ0 : ‖Φ z‖ ≤ M₁ + MH1 := hΦ_ball z (hz.le.trans hR₁.le)
    have hG_split : ‖G z‖ ≤ ‖G z - H z‖ + ‖H z‖ := by
      simpa using norm_add_le (G z - H z) (H z)
    have hdiff_le : ‖G z - H z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * (M₁ + MH1) := by
      rw [hBΦ z (hz.le.trans hR₁.le), norm_mul, norm_pow]
      exact mul_le_mul hB0pow hΦ0 (norm_nonneg _) (Real.exp_pos _).le
    have hM0_half :
        MH0 ≤ (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH0, diskG0]
      have hmax : diskCardX I nodes rstar Lstar R₀ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_left _ _
      have hexp :
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
            Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
            ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                Real.exp ((t₀ : ℝ) *
                  (max (diskCardX I nodes rstar Lstar R₀)
                      (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                    S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    have hM1_half :
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * MH1 ≤
          (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH1, diskG0]
      have hcombine :
          Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) =
            Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hmax : diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_right _ _
      have hexp :
          Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
            ((I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀)
            = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
                  Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4))) *
                      J₀ := by
              ring
        _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by rw [hcombine]
        _ ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    linarith [mul_add (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀)) M₁ MH1]
  have hG_ball0 : DiffContOnCl ℂ G (Metric.ball 0 R₀) := by
    refine ⟨hG.differentiableOn.mono (Metric.ball_subset_ball hR₁.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR₀pos.ne']
    exact hG.continuousOn.mono
      ((Metric.closedBall_subset_ball hR₁).trans subset_closure)
  intro z hz
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₀) := by
    rw [closure_ball (0 : ℂ) hR₀pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hG_ball0 hG_sphere0 hcl

/-- Rearrangement bridge from the normalized lattice lengths `d : Fin (N - 1) → ℝ`
and period `ω ≥ 2` directly to Lemma 5 (`disk_interpolation_bound`). -/
theorem disk_interpolation_of_sorted_dists {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (nodes : ι → ℂ) (ω rstar R₀ R₁ M₁ J₀ : ℝ) (t₀ : ℕ)
    (d : Fin (I.card - 1) → ℝ)
    (hN : 2 ≤ I.card) (hω : 2 ≤ ω) (hr : 0 ≤ rstar)
    (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁) (hJ₀ : 0 ≤ J₀)
    (hd : ∀ i, 1 ≤ d i)
    (hinDisk : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hmatch : ∀ w₀ ∈ I, ∃ e : {s // s ∈ I.erase w₀} ≃ Fin (I.card - 1),
      ∀ s : {s // s ∈ I.erase w₀}, ω * d (e s) ≤ ‖nodes w₀ - nodes s.val‖)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    (hOuter : ∀ z : ℂ, ‖z‖ = R₁ → ‖G z‖ ≤ M₁)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀) :
    let Lstar := ((I.card : ℝ) - 1) * Real.log ω + ∑ i, Real.log (d i)
    let S₁ := ∑ i, (d i)⁻¹
    let S₂ := ∑ i, ((d i)⁻¹) ^ 2
    ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
  intro Lstar S₁ S₂
  have hωpos : 0 < ω := by linarith
  have hsep (w₀ : ι) (hw₀ : w₀ ∈ I) (s : ι) (hs : s ∈ I.erase w₀) :
      2 ≤ ‖nodes w₀ - nodes s‖ := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    have h1 : 1 ≤ d (e ⟨s, hs⟩) := hd _
    have h2 : 2 ≤ ω * d (e ⟨s, hs⟩) := by nlinarith
    exact h2.trans (he ⟨s, hs⟩)
  have hL (w₀ : ι) (hw₀ : w₀ ∈ I) :
      Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖ := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    have hsum_eq :
        ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖ =
          ∑ s : {s // s ∈ I.erase w₀}, Real.log ‖nodes w₀ - nodes s.val‖ :=
      (sum_attach (I.erase w₀) (fun s ↦ Real.log ‖nodes w₀ - nodes s‖)).symm
    rw [hsum_eq]
    have hlog_le (s : {s // s ∈ I.erase w₀}) :
        Real.log ω + Real.log (d (e s)) ≤ Real.log ‖nodes w₀ - nodes s.val‖ := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      rw [← Real.log_mul hωpos.ne' hdpos.ne']
      exact Real.log_le_log (mul_pos hωpos hdpos) (he s)
    calc
      Lstar = ∑ i : Fin (I.card - 1), (Real.log ω + Real.log (d i)) := by
            dsimp [Lstar]
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
      _ = ∑ s : {s // s ∈ I.erase w₀}, (Real.log ω + Real.log (d (e s))) :=
            (Equiv.sum_comp e (fun i ↦ Real.log ω + Real.log (d i))).symm
      _ ≤ ∑ s : {s // s ∈ I.erase w₀}, Real.log ‖nodes w₀ - nodes s.val‖ :=
            sum_le_sum fun s _ ↦ hlog_le s
  have hS₁ (w₀ : ι) (hw₀ : w₀ ∈ I) :
      ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2 := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    rw [← sum_attach (I.erase w₀) (fun s ↦ ‖nodes w₀ - nodes s‖⁻¹)]
    have hterm (s : {s // s ∈ I.erase w₀}) :
        ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (d (e s))⁻¹ / 2 := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      have h2d : 2 * d (e s) ≤ ‖nodes w₀ - nodes s.val‖ :=
        (mul_le_mul_of_nonneg_right hω hdpos.le).trans (he s)
      calc
        ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (2 * d (e s))⁻¹ :=
          inv_anti₀ (by positivity) h2d
        _ = (d (e s))⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
    calc
      ∑ s : {s // s ∈ I.erase w₀}, ‖nodes w₀ - nodes s.val‖⁻¹
          ≤ ∑ s : {s // s ∈ I.erase w₀}, (d (e s))⁻¹ / 2 := sum_le_sum fun s _ ↦ hterm s
      _ = ∑ i : Fin (I.card - 1), (d i)⁻¹ / 2 :=
            Equiv.sum_comp e (fun i ↦ (d i)⁻¹ / 2)
      _ = S₁ / 2 := by dsimp [S₁]; rw [sum_div]
  have hS₂ (w₀ : ι) (hw₀ : w₀ ∈ I) :
      ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4 := by
    obtain ⟨e, he⟩ := hmatch w₀ hw₀
    rw [← sum_attach (I.erase w₀) (fun s ↦ (‖nodes w₀ - nodes s‖⁻¹) ^ 2)]
    have hterm (s : {s // s ∈ I.erase w₀}) :
        (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2 ≤ ((d (e s))⁻¹) ^ 2 / 4 := by
      have hdpos : 0 < d (e s) := zero_lt_one.trans_le (hd _)
      have h2d : 2 * d (e s) ≤ ‖nodes w₀ - nodes s.val‖ :=
        (mul_le_mul_of_nonneg_right hω hdpos.le).trans (he s)
      have hinv : ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (d (e s))⁻¹ / 2 := by
        calc
          ‖nodes w₀ - nodes s.val‖⁻¹ ≤ (2 * d (e s))⁻¹ := inv_anti₀ (by positivity) h2d
          _ = (d (e s))⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
      calc
        (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2 ≤ ((d (e s))⁻¹ / 2) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
        _ = ((d (e s))⁻¹) ^ 2 / 4 := by ring
    calc
      ∑ s : {s // s ∈ I.erase w₀}, (‖nodes w₀ - nodes s.val‖⁻¹) ^ 2
          ≤ ∑ s : {s // s ∈ I.erase w₀}, ((d (e s))⁻¹) ^ 2 / 4 := sum_le_sum fun s _ ↦ hterm s
      _ = ∑ i : Fin (I.card - 1), ((d i)⁻¹) ^ 2 / 4 :=
            Equiv.sum_comp e (fun i ↦ ((d i)⁻¹) ^ 2 / 4)
      _ = S₂ / 4 := by dsimp [S₂]; rw [sum_div]
  exact disk_interpolation_bound I nodes rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀ t₀
    hN hr hR₀ hR₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G hG hOuter hJets

end DivisionAndMaxModulus

end GammaMeasure
