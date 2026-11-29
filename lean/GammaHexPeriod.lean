/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under the Apache 2.0 license. Adapted from lean-DLMF at
1585f72ef686b908561923261945614cd174d852 to the full-period Weierstrass API.
-/
module
public import GammaHexLattice

/-! DLMF 23.5.8 for the Gamma-normalized hexagonal lattice. -/
@[expose] public noncomputable section

namespace GammaMeasure.HexPeriod


open Set Filter Topology

/-- Rolle: a continuous function whose derivative never vanishes is injective. -/
theorem injOn_Icc_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {α β : ℝ} (hc : ContinuousOn f (Icc α β))
    (hd : ∀ t ∈ Ioo α β, HasDerivAt f (f' t) t) (hne : ∀ t ∈ Ioo α β, f' t ≠ 0) :
    InjOn f (Icc α β) := by
  have key : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x < y → f x ≠ f y := by
    intro x hx y hy hxy hfxy
    obtain ⟨c, hc', hc0⟩ := exists_hasDerivAt_eq_zero hxy (hc.mono (Icc_subset_Icc hx.1 hy.2))
      hfxy (fun t ht => hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
    exact hne c ⟨hx.1.trans_lt hc'.1, hc'.2.trans_le hy.2⟩ hc0
  intro x hx y hy hxy
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · exact key x hx y hy h hxy
  · exact key y hy x hx h hxy.symm

/-- Image of an initial open interval under a continuous strictly decreasing function. -/
theorem image_Ioo_of_strictAntiOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictAntiOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f y) (f lo) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha htI hy ht.2, ha hlo htI ht.1⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.2.ne rfl
    · rintro rfl; exact hu.1.ne' rfl

/-- Image of an initial open interval under a continuous strictly increasing function. -/
theorem image_Ioo_of_strictMonoOn_Icc {f : ℝ → ℝ} {lo hi y : ℝ}
    (hc : ContinuousOn f (Icc lo hi)) (ha : StrictMonoOn f (Icc lo hi)) (hy : y ∈ Icc lo hi) :
    f '' Ioo lo y = Ioo (f lo) (f y) := by
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl, hy.1.trans hy.2⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htI : t ∈ Icc lo hi := ⟨ht.1.le, ht.2.le.trans hy.2⟩
    exact ⟨ha hlo htI ht.1, ha htI hy ht.2⟩
  · intro hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hy.1 (hc.mono (Icc_subset_Icc le_rfl hy.2))
      ⟨hu.1.le, hu.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact hu.1.ne rfl
    · rintro rfl; exact hu.2.ne rfl

/-- A function on `(0, c]` with nonvanishing derivative tending to `+∞` at `0` is strictly
decreasing, and maps `(0, x)` onto `(f x, ∞)`. -/
theorem strictAntiOn_Ioc_of_tendsto_atTop {f f' : ℝ → ℝ} {c : ℝ}
    (hcont : ∀ t ∈ Ioc 0 c, ContinuousAt f t) (hd : ∀ t ∈ Ioo 0 c, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ Ioo 0 c, f' t ≠ 0) (hlim : Tendsto f (𝓝[>] 0) atTop) :
    StrictAntiOn f (Ioc 0 c) ∧ ∀ x ∈ Ioc 0 c, f '' Ioo 0 x = Ioi (f x) := by
  -- on `[ε, c]` with `f ε > f c`, `f` is strictly decreasing
  have hanti : ∀ ε ∈ Ioo 0 c, f c ≤ f ε → StrictAntiOn f (Icc ε c) := by
    intro ε hε hfε
    have hcI : ContinuousOn f (Icc ε c) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2⟩).continuousWithinAt
    exact hcI.strictAntiOn_of_injOn_Icc hε.2.le hfε (injOn_Icc_of_hasDerivAt_ne_zero hcI
      (fun t ht => hd t ⟨hε.1.trans ht.1, ht.2⟩) (fun t ht => hne t ⟨hε.1.trans ht.1, ht.2⟩))
  -- small `ε` with `f ε` large
  have hsmall : ∀ M : ℝ, ∀ s > 0, ∃ ε ∈ Ioo 0 s, M < f ε := by
    intro M s hs
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), M < f t := hlim.eventually (eventually_gt_atTop M)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
    obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
    exact ⟨ε, h2, h1⟩
  have hSA : StrictAntiOn f (Ioc 0 c) := by
    intro s hs t ht hst
    obtain ⟨ε, hε, hfε⟩ := hsmall (f c) s hs.1
    have hεc : ε ∈ Ioo 0 c := ⟨hε.1, hε.2.trans_le hs.2⟩
    exact hanti ε hεc hfε.le ⟨hε.2.le, hs.2⟩ ⟨hε.2.le.trans hst.le, ht.2⟩ hst
  refine ⟨hSA, fun x hx => ?_⟩
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hSA ⟨ht.1, ht.2.le.trans hx.2⟩ hx ht.2
  · intro hu
    obtain ⟨ε, hε, hfε⟩ := hsmall u x hx.1
    have hcI : ContinuousOn f (Icc ε x) := fun t ht =>
      (hcont t ⟨hε.1.trans_le ht.1, ht.2.trans hx.2⟩).continuousWithinAt
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hε.2.le hcI ⟨(mem_Ioi.mp hu).le, hfε.le⟩
    refine ⟨t, ⟨hε.1.trans_le ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    rintro rfl; exact (mem_Ioi.mp hu).ne rfl


open Set

open MeasureTheory

/-- Change of variables for `∫ du/√Q(u)`: if `|f'| = 2√(Q ∘ f)` on `s` and `f` is injective
there, then the integral of `1/√Q` over `f(s)` is twice the measure of `s`. -/
theorem integral_image_one_div_sqrt {s : Set ℝ} (hs : MeasurableSet s) {f f' Q : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (hQ : ∀ x ∈ s, 0 < Q (f x)) (hd : ∀ x ∈ s, |f' x| = 2 * Real.sqrt (Q (f x))) :
    ∫ u in f '' s, 1 / Real.sqrt (Q u) = 2 * volume.real s := by
  rw [integral_image_eq_integral_abs_deriv_smul hs hf hinj]
  rw [setIntegral_congr_fun hs (g := fun _ => (2 : ℝ)) (fun x hx => ?_)]
  · rw [setIntegral_const, smul_eq_mul, mul_comm]
  · have := Real.sqrt_pos.mpr (hQ x hx)
    simp only [smul_eq_mul]
    rw [hd x hx]
    field_simp



open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real
namespace HalfPeriods
/-- No integer multiple of `c > 0` lies strictly between `0` and `c`. -/
private lemma false_of_eq_int_mul_of_lt {c t : ℝ} (hc : 0 < c) {m : ℤ} (h : t = m * c)
    (h0 : 0 < t) (h1 : t < c) : False := by
  subst h
  have hm0 : (0 : ℝ) < m := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have hm1 : (m : ℝ) < 1 := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < 1 := by exact_mod_cast hm1
  omega

/-- An equianharmonic lattice is invariant under multiplication by `e^{πi/3}`. -/
private lemma mem_lattice_iff_div_rho {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    ∀ z, z ∈ H.lattice ↔ z / cexp (π * I / 3) ∈ H.lattice := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  intro z
  simp only [H.mem_lattice_iff, h3]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m + n, -m, ?_⟩
    rw [div_eq_mul_inv, hρi]; push_cast; linear_combination (-2 * n * H.ω₁) * hρ2
  · rintro ⟨m, n, hmn⟩
    refine ⟨-n, m + n, ?_⟩
    have : z = ρ * (2 * m * H.ω₁ + 2 * n * (ρ * H.ω₁)) := by rw [← hmn]; field_simp
    rw [this]; push_cast; linear_combination (2 * n * H.ω₁) * hρ2

/-- For an equianharmonic lattice, `e₃ = -ρe₁` and `e₂ = (ρ - 1)e₁` with `ρ = e^{πi/3}`. -/
private lemma equianharmonic_e {H : HalfPeriods} (h3 : H.ω₃ = cexp (π * I / 3) * H.ω₁) :
    H.e 3 = -cexp (π * I / 3) * H.e 1 ∧ H.e 2 = (cexp (π * I / 3) - 1) * H.e 1 := by
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hρi : ρ⁻¹ = 1 - ρ := by
    apply inv_eq_of_mul_eq_one_right; linear_combination -hρ2
  have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3)
  have e3 : H.e 3 = ρ⁻¹ ^ 2 * H.e 1 := by
    rw [HalfPeriods.e, HalfPeriods.e, HalfPeriods.halfPeriod_three, HalfPeriods.halfPeriod_one,
      h3, hp]
  have e2 : H.e 2 = ρ⁻¹ ^ 2 * H.e 3 := by
    have h1 := hp (ρ * H.ω₁)
    have hper : H.weierstrassP (ρ * (ρ * H.ω₁)) = H.weierstrassP H.ω₂ := by
      have hz : ρ * (ρ * H.ω₁) = -H.ω₂ - 2 * H.halfPeriod 1 := by
        rw [HalfPeriods.halfPeriod_one, HalfPeriods.ω₂, h3]; linear_combination H.ω₁ * hρ2
      have := H.weierstrassP_add_two_mul_halfPeriod (-H.ω₂ - 2 * H.halfPeriod 1) (j := 1)
        (by simp)
      rw [hz, ← this, show -H.ω₂ - 2 * H.halfPeriod 1 + 2 * H.halfPeriod 1 = -H.ω₂ by ring]
      exact H.periodPair.weierstrassP_neg H.ω₂
    have : H.e 3 = H.weierstrassP (ρ * H.ω₁) := by
      rw [HalfPeriods.e, HalfPeriods.halfPeriod_three, h3]
    rw [this, ← h1, hper]; rfl
  have hsq : ρ⁻¹ ^ 2 = -ρ := by rw [hρi]; linear_combination hρ2
  rw [hsq] at e2 e3
  refine ⟨e3, ?_⟩
  rw [e2, e3]; linear_combination (H.e 1) * hρ2

/-- DLMF 23.5.7: for an equianharmonic lattice
`e₁ = e^{2πi/3}e₃ = e^{-2πi/3}e₂ = Γ(1/3)⁶/(2^{14/3}π²ω₁²)`. -/
theorem IsEquianharmonic.roots {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.e 1 = cexp (2 * π * I / 3) * H.e 3 ∧ H.e 1 = cexp (-(2 * π * I / 3)) * H.e 2 ∧
      H.e 1 = (Real.Gamma (1 / 3) : ℂ) ^ 6 / ((2 : ℂ) ^ (14 / 3 : ℂ) * π ^ 2 * H.ω₁ ^ 2) := by
  obtain ⟨h1im, h1re, h3⟩ := h
  obtain ⟨e3, e2⟩ := equianharmonic_e h3
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  have hρ0 : ρ ≠ 0 := Complex.exp_ne_zero _
  have hA : cexp (2 * π * I / 3) = ρ ^ 2 := by
    rw [hρ, ← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hB : cexp (-(2 * π * I / 3)) = -ρ := by
    have h1 : cexp (-(2 * π * I / 3)) * ρ ^ 2 = 1 := by
      rw [← hA, ← Complex.exp_add]; simp
    have h2 : ρ ^ 2 * (-ρ) = 1 := by linear_combination (-(ρ + 1)) * hρ2
    exact mul_right_cancel₀ (pow_ne_zero 2 hρ0) (by rw [h1]; linear_combination -h2)
  refine ⟨by rw [hA, e3]; linear_combination (H.e 1 * (ρ + 1)) * hρ2,
    by rw [hB, e2]; linear_combination (H.e 1) * hρ2, ?_⟩
  -- the real half-period `a`
  set a := H.ω₁.re with ha_def
  have ha : 0 < a := h1re
  have hω₁ : H.ω₁ = (a : ℂ) := Complex.ext rfl (by simp [h1im])
  have hρv : ρ = (1 + Real.sqrt 3 * I) / 2 := by rw [hρ]; exact exp_pi_I_div_three_eq
  have hs3 : 0 < Real.sqrt 3 := by positivity
  -- lattice coordinates
  have hcoord : ∀ z ∈ H.lattice, ∃ n : ℤ, z.im = n * (a * Real.sqrt 3) ∧
      (z.im = 0 → ∃ m : ℤ, z.re = m * (2 * a)) := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    rw [h3, hω₁, hρv]
    refine ⟨n, by simp; ring, fun h0 => ⟨m, ?_⟩⟩
    have hn0 : (n : ℝ) = 0 := by
      simp only [add_im, mul_im, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im, mul_zero,
          sub_zero, ofReal_im, zero_mul, add_zero, ofReal_re, div_ofNat_re, add_re, one_re,
          I_re, I_im, mul_one, sub_self, one_div, div_ofNat_im, one_im, zero_add, mul_eq_zero,
          OfNat.ofNat_ne_zero, Int.cast_eq_zero, false_or, div_eq_zero_iff, Nat.ofNat_nonneg,
          Real.sqrt_eq_zero, or_self] at h0
      rcases h0 with h | h
      · simp [h]
      · exact absurd h ha.ne'
    simp [hn0]; ring
  have hinv : ∀ z, z ∈ H.periodPair.lattice → (starRingEnd ℂ) z ∈ H.periodPair.lattice := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := H.mem_lattice_iff.mp hz
    refine H.mem_lattice_iff.mpr ⟨m + n, -n, ?_⟩
    have hcρ : (starRingEnd ℂ) ρ = 1 - ρ := by
      rw [hρv, map_div₀, map_add, map_one, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
    rw [h3, hω₁]
    simp only [map_add, map_mul, conj_ofReal, map_intCast, map_ofNat, hcρ]
    push_cast; ring
  have hR : ∀ t : ℝ, (H.weierstrassP (t : ℂ)).im = 0 := fun t =>
    H.weierstrassP_real hinv t
  have hnotR : ∀ t : ℝ, 0 < t → t < 2 * a → (t : ℂ) ∉ H.lattice := by
    intro t ht0 ht1 hm
    obtain ⟨-, -, hm⟩ := hcoord _ hm
    obtain ⟨m, hm⟩ := hm (by simp)
    have hm' : t = m * (2 * a) := by simpa using hm
    exact false_of_eq_int_mul_of_lt (by linarith) hm' ht0 ht1
  set f : ℝ → ℝ := fun s => (H.weierstrassP (s : ℂ)).re with hf
  have hL : ∀ t ∈ Ioo 0 a, (t : ℂ) ∉ H.lattice ∧ 2 * (t : ℂ) ∉ H.lattice := fun t ht =>
    ⟨hnotR t ht.1 (by linarith [ht.2]), by
      have := hnotR (2 * t) (by linarith [ht.1]) (by linarith [ht.2])
      push_cast at this; exact this⟩
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hPF : ∀ t ∈ Ioo 0 a, HasDerivAt f (H.derivWeierstrassP (t : ℂ) * 1).re t ∧
      (H.derivWeierstrassP (t : ℂ) * 1).re ≠ 0 ∧
      |(H.derivWeierstrassP (t : ℂ) * 1).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (t : ℂ) - H.e 1) * (H.weierstrassP (t : ℂ) - H.e 2) *
          (H.weierstrassP (t : ℂ) - H.e 3)‖ :=
    fun t ht => H.hasDerivAt_re_weierstrassP_comp (by simp) hγ hL (fun t _ => hR t) ht
  have hcont : ∀ t ∈ Ioc 0 a, ContinuousAt f t := fun t ht =>
    H.continuousAt_re_weierstrassP_comp hγ (hnotR t ht.1 (by linarith [ht.2]))
  obtain ⟨hSA, himg⟩ := strictAntiOn_Ioc_of_tendsto_atTop (c := a) hcont
    (fun t ht => (hPF t ht).1) (fun t ht => (hPF t ht).2.1)
    (tendsto_re_weierstrassP_ofReal_nhdsGT_zero H.periodPair)
  set c := (H.e 1).re with hc_def
  have he1 : H.e 1 = (c : ℂ) := by
    refine Complex.ext rfl ?_
    have := hR a
    simpa [HalfPeriods.e, hω₁] using this
  have hfa : f a = c := by simp [hf, hc_def, HalfPeriods.e, hω₁]
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨-, -, d13⟩ := H.e_distinct
    apply d13; rw [e3, he1, h0]; simp
  have himρ : ∀ t : ℝ, (ρ * (t : ℂ)).im = Real.sqrt 3 / 2 * t := fun t => by
    rw [hρv]; simp
  have hcpos : 0 < c := by
    by_contra hneg
    have hneg' : c < 0 := lt_of_le_of_ne (not_lt.mp hneg) hc0
    have h0 : (0 : ℝ) ∈ f '' Ioo 0 a := by rw [himg a ⟨ha, le_rfl⟩, hfa]; exact hneg'
    obtain ⟨t0, ht0, hft0⟩ := h0
    have hP0 : H.weierstrassP (t0 : ℂ) = 0 := Complex.ext hft0 (hR t0)
    have hnt0 : (t0 : ℂ) ∉ H.lattice := (hL t0 ht0).1
    -- a lattice point with imaginary part `±(√3/2) t0` is impossible
    have himpos : ∀ z ∈ H.lattice, z.im = Real.sqrt 3 / 2 * t0 ∨
        z.im = -(Real.sqrt 3 / 2 * t0) → False := by
      intro z hz hzim
      obtain ⟨n, hn, -⟩ := hcoord z hz
      rcases hzim with h | h
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (n * (2 * a)) := by linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
      · have : Real.sqrt 3 * t0 = Real.sqrt 3 * (((-n : ℤ) : ℝ) * (2 * a)) := by
          push_cast; linarith
        exact false_of_eq_int_mul_of_lt (by linarith) (mul_left_cancel₀ hs3.ne' this) ht0.1
          (by linarith [ht0.2])
    have hnρ : ρ * (t0 : ℂ) ∉ H.lattice := fun hm => himpos _ hm (Or.inl (himρ t0))
    have hp := H.weierstrassP_mul_of_lattice_invariant ρ hρ0 (mem_lattice_iff_div_rho h3) t0
    rw [hP0, mul_zero] at hp
    rcases (weierstrassP_eq_iff H.periodPair hnρ hnt0).mp (hP0.trans hp.symm) with hm | hm
    · exact himpos _ hm (Or.inr (by rw [sub_im, himρ]; simp))
    · exact himpos _ hm (Or.inl (by rw [add_im, himρ]; simp))
  have hlt : ∀ t ∈ Ioo 0 a, c < f t := fun t ht => by
    have := hSA ⟨ht.1, ht.2.le⟩ ⟨ha, le_rfl⟩ ht.2
    rwa [hfa] at this
  have key := integral_image_one_div_sqrt (s := Ioo 0 a) measurableSet_Ioo (f := f)
    (f' := fun t => (H.derivWeierstrassP (t : ℂ) * 1).re) (Q := fun u => u ^ 3 - c ^ 3)
    (fun t (ht : t ∈ Ioo 0 a) => (hPF t ht).1.hasDerivWithinAt)
    (hSA.injOn.mono Ioo_subset_Ioc_self)
    (fun t (ht : t ∈ Ioo 0 a) =>
      sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))
    (fun t (ht : t ∈ Ioo 0 a) => by
      rw [(hPF t ht).2.2]
      have hPr : H.weierstrassP (t : ℂ) = (f t : ℂ) := Complex.ext rfl (by simp [hR t])
      rw [hPr, e2, e3, he1,
        show ((f t : ℂ) - c) * (f t - (ρ - 1) * c) * (f t - -ρ * c) = ((f t ^ 3 - c ^ 3 : ℝ) : ℂ) by
          push_cast; linear_combination (-((f t : ℂ) - c) * (c : ℂ) ^ 2) * hρ2,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ (hlt t ht) hcpos.le (by norm_num)))])
  rw [himg a ⟨ha, le_rfl⟩, hfa, Real.volume_real_Ioo_of_le ha.le,
    integral_Ioi_one_div_sqrt_cube_sub_eq hcpos] at key
  -- algebra
  set p : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hp
  have hp3 : p ^ 3 = 4 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hppos : 0 < p := by positivity
  have h214 : (2 : ℂ) ^ (14 / 3 : ℂ) = ((16 * p : ℝ) : ℂ) := by
    rw [show (14 / 3 : ℂ) = ((14 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
      show (14 / 3 : ℝ) = 4 + 2 / 3 by norm_num,
      Real.rpow_add (by norm_num), hp]
    norm_num
  rw [he1, hω₁, h214]
  have hsc := Real.sq_sqrt hcpos.le
  have hsc0 := Real.sqrt_pos.mpr hcpos
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have hreal : c = Real.Gamma (1 / 3) ^ 6 / (16 * p * π ^ 2 * a ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have k2 : p * Real.Gamma (1 / 3) ^ 3 = 8 * π * a * Real.sqrt c := by
      field_simp at key; linarith
    apply mul_left_cancel₀ (pow_ne_zero 2 hppos.ne')
    linear_combination (16 * π ^ 2 * a ^ 2 * c) * hp3 - (64 * π ^ 2 * a ^ 2) * hsc -
      (p * Real.Gamma (1 / 3) ^ 3 + 8 * π * a * Real.sqrt c) * k2
  rw [hreal]
  push_cast
  ring

/-- DLMF 23.5.8: for an equianharmonic lattice `g₂ = 0` and `g₃ = Γ(1/3)¹⁸/(4πω₁)⁶`. -/
theorem IsEquianharmonic.invariants {H : HalfPeriods} (h : H.IsEquianharmonic) :
    H.g₂ = 0 ∧ H.g₃ = (Real.Gamma (1 / 3) : ℂ) ^ 18 / (4 * π * H.ω₁) ^ 6 := by
  obtain ⟨-, -, hv⟩ := h.roots
  obtain ⟨e3, e2⟩ := equianharmonic_e h.2.2
  set ρ := cexp (π * I / 3) with hρ
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hρ2 : ρ ^ 2 = ρ - 1 := by
    rw [hρ, exp_pi_I_div_three_eq]; ring_nf; rw [I_sq, hs]; ring
  refine ⟨by rw [H.g₂_eq_e.2, e2, e3]; linear_combination (4 * H.e 1 ^ 2) * hρ2, ?_⟩
  have h2 : ((2 : ℂ) ^ (14 / 3 : ℂ)) ^ 3 = 2 ^ 14 := by
    rw [← Complex.cpow_nat_mul, show ((3 : ℕ) : ℂ) * (14 / 3) = ((14 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  have h4 : 4 * H.e 1 * ((ρ - 1) * H.e 1) * (-ρ * H.e 1) = 4 * H.e 1 ^ 3 := by
    linear_combination (-4 * H.e 1 ^ 3) * hρ2
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [H.g₃_eq_e.1, e2, e3, h4, hv, div_pow, mul_pow, mul_pow, h2]
  field_simp
  ring


end HalfPeriods
end GammaMeasure.HexPeriod
