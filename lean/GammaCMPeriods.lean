/-
Copyright (c) 2026.
Upstream author: Shawn Krisman. Released under the Apache 2.0 license.
Adapted from telaviv/waldschmidt-subgroup-theorem, commit
e116a28c34810a802868965d00d2ae986fa627e7 (CM/Rot, CM/Inst and W88/MStarCopyMX).
The hexagonal period in this module is normalized to g₃ = 1.
-/
module
public import LSG.LemniscateIndep.Main

@[expose] public noncomputable section

open Complex PeriodPair LSG.Weierstrass
namespace LSG.CM

variable (L : PeriodPair) {α : ℂ}

/-- `α` permutes the lattice. -/
structure IsLatUnit (L : PeriodPair) (α : ℂ) : Prop where
  ne : α ≠ 0
  mul_mem : ∀ x ∈ L.lattice, α * x ∈ L.lattice
  inv_mul_mem : ∀ x ∈ L.lattice, α⁻¹ * x ∈ L.lattice

/-- Multiplication by `α` as a permutation of the lattice. -/
noncomputable def latEquiv (h : IsLatUnit L α) : L.lattice ≃ L.lattice where
  toFun l := ⟨α * l, h.mul_mem _ l.property⟩
  invFun l := ⟨α⁻¹ * l, h.inv_mul_mem _ l.property⟩
  left_inv l := by ext; simp [← mul_assoc, inv_mul_cancel₀ h.ne]
  right_inv l := by ext; simp [← mul_assoc, mul_inv_cancel₀ h.ne]

lemma zetaSummand_mul (hα : α ≠ 0) (l z : ℂ) :
    zetaSummand (α * l) (α * z) = α⁻¹ * zetaSummand l z := by
  unfold zetaSummand
  rw [← mul_sub, mul_pow]
  simp only [mul_inv, div_eq_mul_inv]
  have : (α ^ 2)⁻¹ = α⁻¹ * α⁻¹ := by rw [sq, mul_inv]
  rw [this]
  field_simp

/-- **`ζ(αz) = α⁻¹ ζ(z)`** when `αΛ = Λ`. -/
theorem zeta_mul (h : IsLatUnit L α) (z : ℂ) : zeta L (α * z) = α⁻¹ * zeta L z := by
  calc zeta L (α * z) = ∑' l : L.lattice, zetaSummand ((latEquiv L h l : L.lattice) : ℂ) (α * z) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => zetaSummand (l : ℂ) (α * z))).symm
    _ = ∑' l : L.lattice, α⁻¹ * zetaSummand (l : ℂ) z := by
        congr 1 with l
        exact zetaSummand_mul h.ne _ _
    _ = α⁻¹ * zeta L z := tsum_mul_left

/-- **`℘(αz) = α⁻² ℘(z)`** when `αΛ = Λ`. -/
theorem weierstrassP_mul (h : IsLatUnit L α) (z : ℂ) :
    L.weierstrassP (α * z) = (α ^ 2)⁻¹ * L.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  calc ∑' l : L.lattice, (1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
      = ∑' l : L.lattice, (1 / (α * z - ((latEquiv L h l : L.lattice) : ℂ)) ^ 2 -
          1 / ((latEquiv L h l : L.lattice) : ℂ) ^ 2) :=
        ((latEquiv L h).tsum_eq (fun l : L.lattice => 1 / (α * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)).symm
    _ = ∑' l : L.lattice, (α ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2) := by
        congr 1 with l
        change 1 / (α * z - α * l) ^ 2 - 1 / (α * l) ^ 2 = _
        rw [← mul_sub, mul_pow, mul_pow]
        simp only [one_div, mul_inv]
        ring
    _ = _ := tsum_mul_left

/-- **`η(αλ) = α⁻¹ η(λ)`** on the lattice. -/
theorem eta_mul (h : IsLatUnit L α) {ω : ℂ} (hω : ω ∈ L.lattice) :
    eta L (α * ω) = α⁻¹ * eta L ω := by
  have ht (u : ℂ) (hu : u ∈ L.lattice) : zeta L u = eta L u := by
    have hz := zeta_add L hu 0
    have h0 := zeta_neg L 0
    rw [neg_zero] at h0
    rw [zero_add] at hz
    linear_combination hz + h0 / 2
  rw [← ht _ (h.mul_mem _ hω), ← ht ω hω, zeta_mul L h]


/-- A period pair `(ω₁, α ω₁)` of a CM lattice with `αΛ = Λ`, `|α| = 1`, `Im α > 0`, `α ∈ ℚ̄`. -/
structure CMData (L : PeriodPair) (α : ℂ) : Prop where
  unit : IsLatUnit L α
  hω : L.ω₂ = α * L.ω₁
  conj_eq : starRingEnd ℂ α = α⁻¹
  im_pos : 0 < α.im
  alg : IsAlgebraic ℚ α

namespace CMData

variable {L} (hd : CMData L α)
include hd

lemma ω₁_ne : L.ω₁ ≠ 0 := by
  intro h
  exact ω₂_ne_zero L (by rw [hd.hω, h, mul_zero])

lemma ne_inv : α - α⁻¹ ≠ 0 := by
  rw [← hd.conj_eq, sub_ne_zero]
  intro h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith [hd.im_pos]

/-- Every lattice point is `(m + nα) ω₁`. -/
lemma mem_lattice_iff {x : ℂ} : x ∈ L.lattice ↔ ∃ m n : ℤ, x = (m + n * α) * L.ω₁ := by
  rw [PeriodPair.mem_lattice, hd.hω]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ring⟩

lemma div_eq {x : ℂ} (hx : x ∈ L.lattice) : ∃ m n : ℤ, x / L.ω₁ = m + n * α := by
  obtain ⟨m, n, rfl⟩ := hd.mem_lattice_iff.mp hx
  exact ⟨m, n, by field_simp [hd.ω₁_ne]⟩

lemma isAlgebraic_div {x : ℂ} (hx : x ∈ L.lattice) : IsAlgebraic ℚ (x / L.ω₁) := by
  obtain ⟨m, n, h⟩ := hd.div_eq hx
  rw [h]
  exact (isAlgebraic_intCast m).add ((isAlgebraic_intCast n).mul hd.alg)

/-- **`η((m + nα) ω₁) = (m + nᾱ) η(ω₁)`**: `η(x) = conj(x/ω₁) η(ω₁)` on the lattice. -/
theorem eta_eq_conj {x : ℂ} (hx : x ∈ L.lattice) :
    eta L x = starRingEnd ℂ (x / L.ω₁) * eta L L.ω₁ := by
  obtain ⟨m, n, hmn⟩ := hd.mem_lattice_iff.mp hx
  have h1 : x / L.ω₁ = m + n * α := by rw [hmn]; field_simp [hd.ω₁_ne]
  have hx' : x = (m : ℂ) * L.ω₁ + (n : ℂ) * (α * L.ω₁) := by rw [hmn]; ring
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := intCast_mul_mem L L.ω₁_mem_lattice m
  have hαω : α * L.ω₁ ∈ L.lattice := hd.unit.mul_mem _ L.ω₁_mem_lattice
  have hn : (n : ℂ) * (α * L.ω₁) ∈ L.lattice := intCast_mul_mem L hαω n
  rw [h1, hx', eta_add L hm hn, eta_zsmul L L.ω₁_mem_lattice, eta_zsmul L hαω,
    eta_mul L hd.unit L.ω₁_mem_lattice, map_add, map_mul, map_intCast, map_intCast,
    hd.conj_eq]
  ring

/-- **Legendre for CM lattices**: `η(ω₁) ω₁ (α − α⁻¹) = 2πi`. -/
theorem eta_one_mul : eta L L.ω₁ * L.ω₁ * (α - α⁻¹) = 2 * Real.pi * I := by
  have hpos : 0 < (L.ω₂ / L.ω₁).im := by
    rw [hd.hω, mul_div_cancel_right₀ _ hd.ω₁_ne]; exact hd.im_pos
  have h := legendre_of_im_pos L hpos
  rw [hd.hω, eta_mul L hd.unit L.ω₁_mem_lattice] at h
  linear_combination h

lemma eta_one_ne : eta L L.ω₁ ≠ 0 := by
  intro h0
  have := hd.eta_one_mul
  rw [h0, zero_mul, zero_mul] at this
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero) this.symm

lemma lattice_smul_mem {x : ℂ} (hx : x ∈ L.lattice) : α * x ∈ L.lattice := hd.unit.mul_mem x hx

end CMData

end LSG.CM
open Complex Module Real PeriodPair LSG.Weierstrass LSG.CM
namespace GammaMeasure.CM
abbrev varpi := LSG.LemniscateIndep.varpi
theorem varpi_pos : 0 < varpi := LSG.LemniscateIndep.varpi_pos
noncomputable def omegaRho : ℝ := Real.Gamma (1 / 3) ^ 3 / (2 * π)
lemma varpi_ne_zero : varpi ≠ 0 := varpi_pos.ne'

noncomputable def etaLem (m n : ℤ) : ℂ := ((m : ℂ) - n * I) * (Real.pi / varpi)

lemma linearIndependent_varpi : LinearIndependent ℝ ![(varpi : ℂ), I * varpi] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
        zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, zero_re,
        mul_eq_zero] at hre
  simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
        add_zero, I_re, I_im, one_mul, zero_add, mul_re, sub_self, zero_im, mul_eq_zero]
        at him
  exact ⟨by simpa [varpi_ne_zero] using hre, by simpa [varpi_ne_zero] using him⟩

noncomputable def lemniscatic : PeriodPair where
  ω₁ := varpi
  ω₂ := I * varpi
  indep := linearIndependent_varpi
lemma omegaRho_pos : 0 < omegaRho := by
  unfold omegaRho
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ ((4 : ℝ) / 3) := by positivity
  have h3 := Real.pi_pos
  positivity

noncomputable def r3 : ℂ := (Real.sqrt 3 : ℂ)

noncomputable def rho : ℂ := (-1 + I * r3) / 2

noncomputable def rhoBar : ℂ := (-1 - I * r3) / 2

lemma linearIndependent_rho : LinearIndependent ℝ ![(omegaRho : ℂ), rho * omegaRho] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hO := omegaRho_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have e1 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).im = t * (Real.sqrt 3 / 2 * omegaRho) := by
    simp [rho, r3]
  have e2 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).re = s * omegaRho - t * (omegaRho / 2) := by
    simp [rho, r3]; ring
  rw [e1] at him; rw [e2] at hre
  simp only [Complex.zero_im, Complex.zero_re] at him hre
  have ht : t = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · exfalso; have : 0 < Real.sqrt 3 / 2 * omegaRho := by positivity
      linarith
  subst ht
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.mp (by linarith : s * omegaRho = 0) with h1 | h1
  · exact h1
  · linarith

noncomputable def equianharmonic : PeriodPair where
  ω₁ := omegaRho
  ω₂ := rho * omegaRho
  indep := linearIndependent_rho

noncomputable def etaRho : ℂ := 2 * Real.pi / (r3 * omegaRho)

noncomputable def etaR (m n : ℤ) : ℂ := ((m : ℂ) + n * rhoBar) * etaRho

lemma varpi_ne_zero' : (varpi : ℂ) ≠ 0 := by exact_mod_cast varpi_ne_zero

lemma I_mul_mem_lem {x : ℂ} (hx : x ∈ lemniscatic.lattice) : I * x ∈ lemniscatic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
  simp only [lemniscatic]; push_cast; ring_nf; rw [Complex.I_sq]; ring

lemma isAlgebraic_I : IsAlgebraic ℚ I :=
  ⟨Polynomial.X ^ 2 + Polynomial.C 1, (Polynomial.monic_X_pow_add_C 1 two_ne_zero).ne_zero,
    by simp⟩

lemma cmLem : CMData lemniscatic I where
  unit := ⟨I_ne_zero, fun x hx => I_mul_mem_lem hx, fun x hx => by
    rw [Complex.inv_I, neg_mul]; exact neg_mem (I_mul_mem_lem hx)⟩
  hω := rfl
  conj_eq := by rw [Complex.conj_I, Complex.inv_I]
  im_pos := by simp
  alg := isAlgebraic_I

/-- `η(ϖ) = π/ϖ` (Legendre). -/
theorem eta_varpi : eta lemniscatic lemniscatic.ω₁ = (Real.pi / varpi : ℝ) := by
  have h := cmLem.eta_one_mul
  rw [Complex.inv_I] at h
  have hv := varpi_ne_zero'
  change eta lemniscatic (varpi : ℂ) * (varpi : ℂ) * (I - -I) = _ at h
  change eta lemniscatic (varpi : ℂ) = _
  push_cast
  rw [eq_div_iff hv]
  linear_combination (-I / 2) * h + (eta lemniscatic (varpi : ℂ) * varpi - Real.pi) * I_sq

/-- `η(mϖ + n iϖ) = etaLem m n`. -/
theorem eta_lem (m n : ℤ) :
    eta lemniscatic (m * lemniscatic.ω₁ + n * lemniscatic.ω₂) = etaLem m n := by
  have hx : (m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂ ∈ lemniscatic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmLem.eta_eq_conj hx, eta_varpi]
  have hv := varpi_ne_zero'
  have : ((m : ℂ) * lemniscatic.ω₁ + n * lemniscatic.ω₂) / lemniscatic.ω₁ = m + n * I := by
    change ((m : ℂ) * varpi + n * (I * varpi)) / varpi = _
    field_simp
  rw [this, etaLem, map_add, map_mul, map_intCast, map_intCast, Complex.conj_I]
  push_cast
  ring

/-! ### `Ω_ρℤ[ρ]` -/

lemma omegaRho_ne_zero' : (omegaRho : ℂ) ≠ 0 := by exact_mod_cast omegaRho_pos.ne'

lemma r3_sq : r3 ^ 2 = 3 := by
  simp [r3, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma r3_ne_zero : r3 ≠ 0 := by
  intro h; have := r3_sq; rw [h] at this; norm_num at this

lemma rho_sq : rho ^ 2 = -1 - rho := by simp only [rho]; ring_nf; rw [Complex.I_sq, r3_sq]; ring

lemma rho_mul_mem {x : ℂ} (hx : x ∈ equianharmonic.lattice) : rho * x ∈ equianharmonic.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  simp only [equianharmonic]; push_cast
  linear_combination (-(n : ℂ) * omegaRho) * rho_sq

lemma rho_ne_zero : rho ≠ 0 := by
  intro h; have := rho_sq; rw [h] at this; norm_num at this

lemma conj_r3 : starRingEnd ℂ r3 = r3 := by simp [r3, Complex.conj_ofReal]

lemma conj_rho : starRingEnd ℂ rho = rhoBar := by
  simp only [rho, rhoBar, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
    Complex.conj_ofNat, conj_r3]
  ring

lemma rho_inv : rho⁻¹ = rhoBar := by
  apply inv_eq_of_mul_eq_one_right
  simp only [rho, rhoBar]
  linear_combination (-(r3 ^ 2) / 4) * Complex.I_sq + (1 / 4 : ℂ) * r3_sq

lemma rhoBar_eq : rhoBar = -1 - rho := by simp only [rho, rhoBar]; ring

lemma cmRho : CMData equianharmonic rho where
  unit := ⟨rho_ne_zero, fun x hx => rho_mul_mem hx, fun x hx => by
    rw [rho_inv, rhoBar_eq, sub_mul, neg_mul, one_mul]
    exact sub_mem (neg_mem hx) (rho_mul_mem hx)⟩
  hω := rfl
  conj_eq := by rw [conj_rho, rho_inv]
  im_pos := by
    simp [rho, r3]
  alg := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
      linear_combination rho_sq

/-- `η(Ω_ρ) = 2π/(√3 Ω_ρ)` (Legendre). -/
theorem eta_omegaRho : eta equianharmonic equianharmonic.ω₁ = etaRho := by
  have h := cmRho.eta_one_mul
  rw [rho_inv] at h
  have hO := omegaRho_ne_zero'
  have hr := r3_ne_zero
  change eta equianharmonic (omegaRho : ℂ) * (omegaRho : ℂ) * (rho - rhoBar) = _ at h
  change eta equianharmonic (omegaRho : ℂ) = _
  have hd : rho - rhoBar = I * r3 := by simp only [rho, rhoBar]; ring
  rw [hd] at h
  rw [etaRho, eq_div_iff (mul_ne_zero hr hO)]
  linear_combination (-I) * h +
    (eta equianharmonic (omegaRho : ℂ) * (r3 * omegaRho) - 2 * Real.pi) * I_sq

/-- `η(mΩ_ρ + nρΩ_ρ) = etaR m n`. -/
theorem eta_rho (m n : ℤ) :
    eta equianharmonic (m * equianharmonic.ω₁ + n * equianharmonic.ω₂) = etaR m n := by
  have hx : (m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂ ∈ equianharmonic.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  rw [cmRho.eta_eq_conj hx, eta_omegaRho]
  have hO := omegaRho_ne_zero'
  have : ((m : ℂ) * equianharmonic.ω₁ + n * equianharmonic.ω₂) / equianharmonic.ω₁ =
      m + n * rho := by
    change ((m : ℂ) * omegaRho + n * (rho * omegaRho)) / omegaRho = _
    field_simp
  rw [this, etaR, map_add, map_mul, map_intCast, map_intCast, conj_rho]

end GammaMeasure.CM
