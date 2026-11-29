/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under the Apache 2.0 license. Adapted from lean-DLMF at
1585f72ef686b908561923261945614cd174d852 to the full-period Weierstrass API.
-/
module
public import GammaCMPeriods
public import GammaHexIntegral

/-! The normalized equianharmonic period. The half-period presentation
uses Mathlib's Weierstrass functions on its underlying full period pair. -/
@[expose] public noncomputable section
open Complex PeriodPair MeasureTheory Set Filter Topology LSG.Weierstrass
open scoped Real ComplexConjugate
namespace GammaMeasure.HexPeriod
/-- DLMF's lattice data (§23.2(i)): nonzero half-periods `ω₁, ω₃` with `ℑ(ω₃/ω₁) > 0`. The
lattice `𝕃` consists of the points `2mω₁ + 2nω₃`, `m, n ∈ ℤ`. -/
structure HalfPeriods where
  /-- The half-period `ω₁`. -/
  ω₁ : ℂ
  /-- The half-period `ω₃`. -/
  ω₃ : ℂ
  /-- The first half-period is nonzero. -/
  ω₁_ne_zero : ω₁ ≠ 0
  /-- The ratio of the half-periods has positive imaginary part, fixing the lattice orientation. -/
  im_div_pos : 0 < (ω₃ / ω₁).im

namespace HalfPeriods

variable (H : HalfPeriods)

/-- The third half-period `ω₂ = -ω₁ - ω₃` (DLMF 23.2.1). -/
def ω₂ : ℂ := -H.ω₁ - H.ω₃

/-- `2ω₁` and `2ω₃` are `ℝ`-linearly independent. -/
theorem linearIndependent_two_mul :
    LinearIndependent ℝ ![2 * H.ω₁, 2 * H.ω₃] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := H.ω₁_ne_zero
  have key : (s : ℂ) + t * (H.ω₃ / H.ω₁) = 0 := by
    have : (2 * H.ω₁) * ((s : ℂ) + t * (H.ω₃ / H.ω₁)) = 0 := by
      rw [← hst]; simp only [Complex.real_smul]; field_simp
    simpa [h1] using this
  have hi := congrArg Complex.im key
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
    Complex.zero_im] at hi
  have ht : t = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · exact h
    · exact absurd h (ne_of_gt H.im_div_pos)
  subst ht
  simpa using key

/-- The bridge to Mathlib: the `PeriodPair` with full periods `2ω₁, 2ω₃`. -/
def periodPair : PeriodPair := ⟨2 * H.ω₁, 2 * H.ω₃, H.linearIndependent_two_mul⟩

/-- Identity under the stated parameter and domain assumptions: `H.periodPair.ω₁ = 2 * H.ω₁`. -/
@[simp] theorem periodPair_ω₁ : H.periodPair.ω₁ = 2 * H.ω₁ := rfl
/-- Identity under the stated parameter and domain assumptions: `H.periodPair.ω₂ = 2 * H.ω₃`. -/
@[simp] theorem periodPair_ω₂ : H.periodPair.ω₂ = 2 * H.ω₃ := rfl

/-- The lattice `𝕃` with generators `2ω₁, 2ω₃`. -/
abbrev lattice : Submodule ℤ ℂ := H.periodPair.lattice

/-- The half-periods indexed as in DLMF: `ω_j` for `j = 1, 2, 3` (junk `0` otherwise). -/
def halfPeriod : ℕ → ℂ
  | 1 => H.ω₁
  | 2 => H.ω₂
  | 3 => H.ω₃
  | _ => 0

/-- Identity under the stated parameter and domain assumptions: `H.halfPeriod 1 = H.ω₁`. -/
@[simp] theorem halfPeriod_one : H.halfPeriod 1 = H.ω₁ := rfl
/-- Identity under the stated parameter and domain assumptions: `H.halfPeriod 2 = H.ω₂`. -/
@[simp] theorem halfPeriod_two : H.halfPeriod 2 = H.ω₂ := rfl
/-- Identity under the stated parameter and domain assumptions: `H.halfPeriod 3 = H.ω₃`. -/
@[simp] theorem halfPeriod_three : H.halfPeriod 3 = H.ω₃ := rfl

/-- `℘(z|𝕃)` for DLMF lattice data. -/
abbrev weierstrassP (z : ℂ) : ℂ := ℘[H.periodPair] z
/-- `℘'(z|𝕃)` for DLMF lattice data. -/
abbrev derivWeierstrassP (z : ℂ) : ℂ := ℘'[H.periodPair] z
/-- The invariant `g₂` (DLMF 23.3.1), Mathlib's `PeriodPair.g₂`. -/
abbrev g₂ : ℂ := H.periodPair.g₂
/-- The invariant `g₃` (DLMF 23.3.2), Mathlib's `PeriodPair.g₃`. -/
abbrev g₃ : ℂ := H.periodPair.g₃

/-- The lattice roots `e_j = ℘(ω_j)` (DLMF 23.3.9), `j = 1, 2, 3`. -/
def e (j : ℕ) : ℂ := H.weierstrassP (H.halfPeriod j)
/-- DLMF §23.2(i): `𝕃 = {2mω₁ + 2nω₃ : m, n ∈ ℤ}`. -/
theorem mem_lattice_iff {z : ℂ} : z ∈ H.lattice ↔ ∃ m n : ℤ, z = 2 * m * H.ω₁ + 2 * n * H.ω₃ := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by simp; ring⟩

/-- Formula under the stated hypotheses: `2 * H.ω₁ ∈ H.lattice`. -/
theorem two_mul_ω₁_mem : 2 * H.ω₁ ∈ H.lattice := H.periodPair.ω₁_mem_lattice
/-- Formula under the stated hypotheses: `2 * H.ω₃ ∈ H.lattice`. -/
theorem two_mul_ω₃_mem : 2 * H.ω₃ ∈ H.lattice := H.periodPair.ω₂_mem_lattice
/-- Formula under the stated hypotheses: `2 * H.ω₂ ∈ H.lattice`. -/
theorem two_mul_ω₂_mem : 2 * H.ω₂ ∈ H.lattice := by
  have : 2 * H.ω₂ = -(2 * H.ω₁) - 2 * H.ω₃ := by simp [ω₂]; ring
  rw [this]
  exact sub_mem (neg_mem H.two_mul_ω₁_mem) H.two_mul_ω₃_mem

/-- Formula under the stated hypotheses: `2 * H.halfPeriod j ∈ H.lattice`. -/
theorem two_mul_halfPeriod_mem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    2 * H.halfPeriod j ∈ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  exacts [H.two_mul_ω₁_mem, H.two_mul_ω₂_mem, H.two_mul_ω₃_mem]

/-- The stated relation follows from the given hypotheses: `H.halfPeriod j ∉ H.lattice`. -/
theorem halfPeriod_notMem {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.halfPeriod j ∉ H.lattice := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · simpa using H.periodPair.ω₁_div_two_notMem_lattice
  · intro h
    have h' : ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₁ + ((-1 / 2 : ℚ) : ℂ) * H.periodPair.ω₂ ∈
        H.periodPair.lattice := by
      convert h using 1; simp [ω₂]; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice).mp h'
    norm_num at this
  · simpa using H.periodPair.ω₂_div_two_notMem_lattice

/-- DLMF 23.2.9: `℘(z + 2ω_j) = ℘(z)`, `j = 1, 2, 3`. -/
theorem weierstrassP_add_two_mul_halfPeriod (z : ℂ) {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.weierstrassP (z + 2 * H.halfPeriod j) = H.weierstrassP z :=
  H.periodPair.weierstrassP_add_coe z ⟨_, H.two_mul_halfPeriod_mem hj⟩

/-- DLMF 23.2.10: `℘'(ω_j) = 0`, `j = 1, 2, 3`. -/
theorem derivWeierstrassP_halfPeriod {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.derivWeierstrassP (H.halfPeriod j) = 0 := by
  have h1 := H.periodPair.derivWeierstrassP_add_coe (-H.halfPeriod j)
    ⟨_, H.two_mul_halfPeriod_mem hj⟩
  have h2 := H.periodPair.derivWeierstrassP_neg (H.halfPeriod j)
  simp only at h1
  rw [show -H.halfPeriod j + 2 * H.halfPeriod j = H.halfPeriod j by ring, h2] at h1
  exact CharZero.eq_neg_self_iff.mp h1
/-- Each half-period lies off the lattice; equivalently `e_j` is a finite value of `℘`. -/
theorem e_root_cubic {j : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    4 * H.e j ^ 3 - H.g₂ * H.e j - H.g₃ = 0 := by
  have h := H.periodPair.derivWeierstrassP_sq (H.halfPeriod j) (H.halfPeriod_notMem hj)
  have h0 := H.derivWeierstrassP_halfPeriod hj
  simp only [HalfPeriods.derivWeierstrassP] at h0
  rw [h0] at h
  simp only [e, HalfPeriods.weierstrassP]
  linear_combination -h

/-- `e_k ≠ e_j` whenever `ω_k + ω_j ∉ 𝕃`. -/
private lemma e_ne_of_halfPeriod_add_not_mem {j k : ℕ} (hj : j ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k ∈ ({1, 2, 3} : Finset ℕ))
    (hjk : H.halfPeriod k + H.halfPeriod j ∉ H.lattice) : H.e k ≠ H.e j :=
  by
    intro he
    rcases (weierstrassP_eq_iff H.periodPair (H.halfPeriod_notMem hj)
      (H.halfPeriod_notMem hk)).mp he with hm | hm
    · have := add_mem hm (H.two_mul_halfPeriod_mem hj)
      exact hjk (by convert this using 1; ring)
    · exact hjk hm
/-- DLMF §23.3(i): the lattice roots `e₁, e₂, e₃` are distinct. -/
theorem e_distinct : H.e 1 ≠ H.e 2 ∧ H.e 2 ≠ H.e 3 ∧ H.e 1 ≠ H.e 3 := by
  have hneg : ∀ j ∈ ({1, 2, 3} : Finset ℕ), -H.halfPeriod j ∉ H.lattice := fun j hj h =>
    H.halfPeriod_notMem hj (by simpa using neg_mem h)
  refine ⟨H.e_ne_of_halfPeriod_add_not_mem (j := 2) (k := 1) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 2) (by simp) (by simp) ?_,
    H.e_ne_of_halfPeriod_add_not_mem (j := 3) (k := 1) (by simp) (by simp) ?_⟩
  · rw [show H.halfPeriod 1 + H.halfPeriod 2 = -H.halfPeriod 3 by simp [ω₂]; ring]
    exact hneg 3 (by simp)
  · rw [show H.halfPeriod 2 + H.halfPeriod 3 = -H.halfPeriod 1 by simp [ω₂]]
    exact hneg 1 (by simp)
  · rw [show H.halfPeriod 1 + H.halfPeriod 3 = -H.halfPeriod 2 by simp [ω₂]; ring]
    exact hneg 2 (by simp)

/-- DLMF 23.3.5: `e₁ + e₂ + e₃ = 0`. -/
theorem e_sum : H.e 1 + H.e 2 + H.e 3 = 0 := by
  obtain ⟨h12, h23, h13⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have r3 := H.e_root_cubic (j := 3) (by simp)
  -- `4(e₁² + e₁e₂ + e₂²) = g₂` and likewise for `(1, 3)`.
  have a12 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · linear_combination h
  have a13 : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) = H.g₂ := by
    have : (H.e 1 - H.e 3) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 3 + H.e 3 ^ 2) - H.g₂) = 0 := by
      linear_combination r1 - r3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · linear_combination h
  have : (H.e 2 - H.e 3) * (4 * (H.e 1 + H.e 2 + H.e 3)) = 0 := by
    linear_combination a12 - a13
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h23
  · linear_combination h / 4

/-- `4(e₁² + e₁e₂ + e₂²) = g₂`. -/
private lemma four_mul_e_sq_add_eq_g₂ : 4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) = H.g₂ := by
  obtain ⟨h12, -, -⟩ := H.e_distinct
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have r2 := H.e_root_cubic (j := 2) (by simp)
  have : (H.e 1 - H.e 2) * (4 * (H.e 1 ^ 2 + H.e 1 * H.e 2 + H.e 2 ^ 2) - H.g₂) = 0 := by
    linear_combination r1 - r2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h12
  · linear_combination h

/-- DLMF 23.3.6: `g₂ = 2(e₁² + e₂² + e₃²) = -4(e₂e₃ + e₃e₁ + e₁e₂)`. -/
theorem g₂_eq_e : H.g₂ = 2 * (H.e 1 ^ 2 + H.e 2 ^ 2 + H.e 3 ^ 2) ∧
    H.g₂ = -4 * (H.e 2 * H.e 3 + H.e 3 * H.e 1 + H.e 1 * H.e 2) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3] at ⊢
  constructor <;> linear_combination -hg

/-- DLMF 23.3.7: `g₃ = 4e₁e₂e₃ = (4/3)(e₁³ + e₂³ + e₃³)`. -/
theorem g₃_eq_e : H.g₃ = 4 * H.e 1 * H.e 2 * H.e 3 ∧
    H.g₃ = 4 / 3 * (H.e 1 ^ 3 + H.e 2 ^ 3 + H.e 3 ^ 3) := by
  have hs := H.e_sum
  have hg := H.four_mul_e_sq_add_eq_g₂
  have r1 := H.e_root_cubic (j := 1) (by simp)
  have h3 : H.e 3 = -H.e 1 - H.e 2 := by linear_combination hs
  rw [h3]
  constructor
  · linear_combination -r1 + H.e 1 * hg
  · linear_combination -r1 + H.e 1 * hg

/-- DLMF §23.3(i): `4x³ - g₂x - g₃ = 4(x - e₁)(x - e₂)(x - e₃)`. -/
theorem cubic_eq_mul (x : ℂ) :
    4 * x ^ 3 - H.g₂ * x - H.g₃ = 4 * (x - H.e 1) * (x - H.e 2) * (x - H.e 3) := by
  have hs := H.e_sum
  have h2 := (H.g₂_eq_e).2
  have h3 := (H.g₃_eq_e).1
  rw [h2, h3]
  linear_combination (4 * x ^ 2) * hs

theorem derivWeierstrassP_sq_eq_prod {z : ℂ} (hz : z ∉ H.lattice) :
    H.derivWeierstrassP z ^ 2 = 4 * (H.weierstrassP z - H.e 1) *
      (H.weierstrassP z - H.e 2) * (H.weierstrassP z - H.e 3) := by
  rw [H.periodPair.derivWeierstrassP_sq z hz, H.cubic_eq_mul]

/-- An equianharmonic lattice (DLMF §23.5(v)): `ω₁ > 0` and `ω₃ = e^{πi/3}ω₁`. -/
def IsEquianharmonic : Prop :=
  H.ω₁.im = 0 ∧ 0 < H.ω₁.re ∧ H.ω₃ = cexp (π * I / 3) * H.ω₁

/-- `e^{πi/3} = (1 + √3 i)/2`. -/
theorem exp_pi_I_div_three_eq : cexp (π * I / 3) = (1 + Real.sqrt 3 * I) / 2 := by
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring


theorem weierstrassP_mul_of_lattice_invariant (c : ℂ) (hc : c ≠ 0)
    (hinv : ∀ z, z ∈ H.lattice ↔ z / c ∈ H.lattice) (z : ℂ) :
    H.weierstrassP (c * z) = c⁻¹ ^ 2 * H.weierstrassP z := by
  have h : LSG.CM.IsLatUnit H.periodPair c := ⟨hc,
    fun w hw ↦ (hinv _).2 (by simpa [hc] using hw),
    fun w hw ↦ by simpa [div_eq_inv_mul] using (hinv w).1 hw⟩
  simpa [inv_pow] using LSG.CM.weierstrassP_mul _ h z

theorem weierstrassP_real (hinv : ∀ z, z ∈ H.lattice → conj z ∈ H.lattice) (t : ℝ) :
    (H.weierstrassP t).im = 0 := by
  let e : H.lattice ≃ H.lattice := {
    toFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    invFun := fun z ↦ ⟨conj z, hinv z z.property⟩
    left_inv := fun z ↦ Subtype.ext (by simp)
    right_inv := fun z ↦ Subtype.ext (by simp) }
  apply Complex.conj_eq_iff_im.mp
  change conj (∑' w : H.lattice, (1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)) = _
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow, conj_ofReal]
  exact e.tsum_eq (fun w : H.lattice ↦ 1 / ((t : ℂ) - w) ^ 2 - 1 / (w : ℂ) ^ 2)

/-- Along an affine path `γ` (derivative `v`, `‖v‖ = 1`) on which `℘` is real and which avoids the
half-lattice, `t ↦ ℜ℘(γ(t))` has the nonvanishing derivative `ℜ(℘'(γ(t))v)` of modulus
`2√‖(℘ - e₁)(℘ - e₂)(℘ - e₃)‖`. -/
theorem hasDerivAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hv : ‖v‖ = 1)
    (hγ : ∀ t, HasDerivAt γ v t) {α β : ℝ}
    (hL : ∀ t ∈ Ioo α β, γ t ∉ H.lattice ∧ 2 * γ t ∉ H.lattice)
    (hR : ∀ t ∈ Ioo α β, (H.weierstrassP (γ t)).im = 0) {t : ℝ} (ht : t ∈ Ioo α β) :
    HasDerivAt (fun s => (H.weierstrassP (γ s)).re) (H.derivWeierstrassP (γ t) * v).re t ∧
      (H.derivWeierstrassP (γ t) * v).re ≠ 0 ∧
      |(H.derivWeierstrassP (γ t) * v).re| = 2 * Real.sqrt
        ‖(H.weierstrassP (γ t) - H.e 1) * (H.weierstrassP (γ t) - H.e 2) *
          (H.weierstrassP (γ t) - H.e 3)‖ := by
  obtain ⟨h1, h2⟩ := hL t ht
  have hF : HasDerivAt (fun s => H.weierstrassP (γ s)) (H.derivWeierstrassP (γ t) * v) t :=
    (hasDerivAt_weierstrassP H.periodPair h1).comp t (hγ t)
  set D := H.derivWeierstrassP (γ t) * v with hD
  have hre : HasDerivAt (fun s => (H.weierstrassP (γ s)).re) D.re t := by
    exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) D.im t := by
    exact (Complex.imCLM.hasFDerivAt).comp_hasDerivAt t hF
  have him0 : D.im = 0 := by
    have hc : HasDerivAt (fun s => (H.weierstrassP (γ s)).im) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hR s hs
    exact him.unique hc
  have hnorm : ‖D‖ = |D.re| := (Complex.abs_re_eq_norm.mpr him0).symm
  have hP : H.derivWeierstrassP (γ t) ≠ 0 :=
    derivWeierstrassP_ne_zero H.periodPair h2
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hD0 : D ≠ 0 := mul_ne_zero hP hv0
  refine ⟨hre, ?_, ?_⟩
  · intro h0; apply hD0; rw [← norm_eq_zero, hnorm, h0, abs_zero]
  · have hsq := H.derivWeierstrassP_sq_eq_prod h1
    have hn : |D.re| ^ 2 = 4 * ‖(H.weierstrassP (γ t) - H.e 1) *
        (H.weierstrassP (γ t) - H.e 2) * (H.weierstrassP (γ t) - H.e 3)‖ := by
      rw [← hnorm, hD, norm_mul, hv, mul_one, ← norm_pow, hsq,
        show ∀ x y z : ℂ, 4 * x * y * z = 4 * (x * y * z) by intros; ring, norm_mul]
      norm_num
    rw [← Real.sqrt_sq (abs_nonneg D.re), hn, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Continuity of `t ↦ ℜ℘(γ(t))` off the lattice. -/
theorem continuousAt_re_weierstrassP_comp {γ : ℝ → ℂ} {v : ℂ} (hγ : ∀ t, HasDerivAt γ v t)
    {t : ℝ} (ht : γ t ∉ H.lattice) : ContinuousAt (fun s => (H.weierstrassP (γ s)).re) t :=
  Complex.continuous_re.continuousAt.comp
    ((hasDerivAt_weierstrassP H.periodPair ht).comp t (hγ t)).continuousAt

end HalfPeriods

theorem tendsto_re_weierstrassP_ofReal_nhdsGT_zero (L : PeriodPair) :
    Tendsto (fun t : ℝ => (℘[L] (t : ℂ)).re) (𝓝[>] 0) atTop := by
  have hg : ContinuousAt (fun x : ℂ ↦ ℘[L] x - 1 / (x - 0) ^ 2) 0 := by
    simp_rw [sub_zero, weierstrassP_eq_except_zero L, add_sub_cancel_right]
    exact continuousAt_weierstrassPExcept_zero L
  have h1 : ContinuousAt (fun t : ℝ => ℘[L] t - 1 / ((t : ℂ) - 0) ^ 2) 0 :=
    hg.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  obtain ⟨C, hgc⟩ : ∃ C, Tendsto (fun t : ℝ => (℘[L] t - 1 / ((t : ℂ) - 0) ^ 2).re)
      (𝓝[>] 0) (𝓝 C) :=
    ⟨_, (Complex.continuous_re.continuousAt.comp h1).tendsto.mono_left nhdsWithin_le_nhds⟩
  have hinf : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    simpa [Function.comp_def, inv_pow] using this
  refine (hinf.atTop_add hgc).congr' ?_
  filter_upwards with t
  have : (1 / ((t : ℂ) - 0) ^ 2) = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  simp only [this, sub_re, ofReal_re]
  ring

end GammaMeasure.HexPeriod
