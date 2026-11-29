module
public import GammaMeasure

@[expose] public section
namespace GammaMeasure
open Finset NumberField Height

/-!
# Number-field determinant lower bound for Lemma 4

This module proves the product-formula determinant lower bound of Lemma 4 in
`paper/main.tex` for an actual invertible matrix `A : Matrix (Fin L) (Fin L) K`
over a number field `K`, starting from `GammaMeasure.distinguished_place_lower`.

## Height normalization

In Mathlib (`Mathlib.NumberTheory.Height.NumberField`), `Height.mulHeight` and
`Height.logHeight` are **relative** (field-dependent, i.e., not divided by
`[K : ℚ]`) projective heights:
- `mulAffHeight c = Height.mulHeight (affineLift c)` is the relative
  multiplicative affine height of `c : ι → K`, where `affineLift c = Option.elim' 1 c`
  prepends `1` to `c`.
- `relAffLogHeight c = Height.logHeight (affineLift c) = Real.log (mulAffHeight c)`
  is the relative logarithmic affine height.
- `absAffLogHeight c = relAffLogHeight c / Module.finrank ℚ K` is the
  **absolute** logarithmic affine height `h_aff(c)` used in the paper.

Thus `relAffLogHeight c = [K : ℚ] * absAffLogHeight c` (an exact factor of
`[K : ℚ] = Module.finrank ℚ K` between Mathlib's `Height.logHeight` and the
paper's `h_aff`). With `absAffLogHeight` and `[K : ℚ] ≤ d`, the archimedean
Hadamard contribution at all places `v ≠ w` is
`(([K : ℚ] - w.mult) / 2) * L * log L ≤ (d / 2) * L * log L`,
reproducing the paper's exact constant `(d / 2) * L * log L`.
-/

section AffineHeight

/-- Adjoin a `1` coordinate to turn an affine tuple `c : ι → K` into a
projective tuple `Option ι → K`. -/
def affineLift {R : Type*} [One R] {α : Type*} (c : α → R) : Option α → R :=
  Option.elim' 1 c

lemma affineLift_ne_zero {K : Type*} [Field K] {ι : Type*} (c : ι → K) :
    affineLift c ≠ 0 := by
  intro h
  have h0 : affineLift c none = 0 := congrFun h none
  simp [affineLift] at h0

section BasicBounds

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

lemma one_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) :
    1 ≤ ⨆ i, v (affineLift c i) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun i ↦ v (affineLift c i)) none le_rfl

lemma apply_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) (i : ι) :
    v (c i) ≤ ⨆ k, v (affineLift c k) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun k ↦ v (affineLift c k)) (some i) le_rfl

lemma iSup_affineLift_nonneg (v : AbsoluteValue K ℝ) (c : ι → K) :
    0 ≤ ⨆ i, v (affineLift c i) :=
  zero_le_one.trans (one_le_iSup_affineLift v c)

end BasicBounds

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- Relative multiplicative affine height of a tuple `c : ι → K` over `K`. -/
noncomputable def mulAffHeight (c : ι → K) : ℝ :=
  Height.mulHeight (affineLift c)

/-- Relative logarithmic affine height of a tuple `c : ι → K` over `K`
(Mathlib's `Height.logHeight` convention, not divided by `[K : ℚ]`). -/
noncomputable def relAffLogHeight (c : ι → K) : ℝ :=
  Height.logHeight (affineLift c)

/-- Absolute logarithmic affine height `h_aff(c)` of a tuple `c : ι → K`
(normalized by `1 / [K : ℚ]`, matching the paper's `h_{\rm aff}`). -/
noncomputable def absAffLogHeight (c : ι → K) : ℝ :=
  relAffLogHeight c / (Module.finrank ℚ K : ℝ)

lemma relAffLogHeight_eq_log_mulAffHeight (c : ι → K) :
    relAffLogHeight c = Real.log (mulAffHeight c) :=
  rfl

lemma relAffLogHeight_eq_finrank_mul_abs (c : ι → K) :
    relAffLogHeight c = (Module.finrank ℚ K : ℝ) * absAffLogHeight c := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  dsimp [absAffLogHeight]
  field_simp [hd]

lemma mulAffHeight_eq (c : ι → K) :
    mulAffHeight c =
      (∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift c i) :=
  NumberField.mulHeight_eq (affineLift_ne_zero c)

lemma one_le_mulAffHeight [Finite ι] (c : ι → K) : 1 ≤ mulAffHeight c := by
  rw [mulAffHeight_eq]
  have hinf : (1 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult :=
    Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun v _ ↦ one_le_pow₀ (one_le_iSup_affineLift v.val c))
  exact one_le_mul_of_one_le_of_one_le hinf
    (one_le_finprod fun v ↦ one_le_iSup_affineLift v.val c)

lemma mulAffHeight_pos [Finite ι] (c : ι → K) : 0 < mulAffHeight c :=
  zero_lt_one.trans_le (one_le_mulAffHeight c)

lemma zero_le_relAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ relAffLogHeight c :=
  Real.log_nonneg (one_le_mulAffHeight c)

lemma zero_le_absAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ absAffLogHeight c :=
  div_nonneg (zero_le_relAffLogHeight c) (Nat.cast_nonneg _)

lemma hasFiniteMulSupport_iSup_affineLift [Finite ι] (c : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) := by
  classical
  have hsub :
      Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) ⊆
        ⋃ i : ι, {v : FinitePlace K | c i ≠ 0 ∧ v (c i) ≠ 1} := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    have hgt : 1 < ⨆ k, v (affineLift c k) :=
      lt_of_le_of_ne (one_le_iSup_affineLift v.val c) (Ne.symm hv)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift c k))
    rw [← hk] at hgt
    cases k with
    | none =>
      simp [affineLift] at hgt
    | some i =>
      simp only [affineLift, Option.elim'_some] at hgt
      refine Set.mem_iUnion.mpr ⟨i, ?_, ne_of_gt hgt⟩
      intro hci
      rw [hci, map_zero] at hgt
      linarith
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ ?_) hsub
  by_cases hci : c i = 0
  · simp [hci]
  · refine (FinitePlace.hasFiniteMulSupport hci).subset fun v hv ↦ ?_
    exact hv.2

end AffineHeight

section ArchimedeanHadamard

open InnerProductSpace in
/-- Hadamard's determinant inequality for a complex matrix with column sup-norm
bounds, derived directly from `GammaMeasure.projected_determinant` and
Cauchy–Schwarz. -/
theorem hadamard_det_norm_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (C : Fin L → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hM : ∀ i j, ‖M i j‖ ≤ C j) :
    ‖M.det‖ ≤ (Real.sqrt L) ^ L * ∏ j, C j := by
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  let f : Fin L → EuclideanSpace ℂ (Fin L) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hmat : b.toBasis.toMatrix f = M := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have hdet : b.toBasis.det f = M.det := by
    rw [b.toBasis.det_apply, hmat]
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = Fintype.card (Fin L) := by
    simp
  have hproj (j : Fin L) :
      ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) j) (f j)‖ ≤ Real.sqrt L * C j := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((gramSchmidtOrthonormalBasis hd f) j) (f j)
    have hunit : ‖(gramSchmidtOrthonormalBasis hd f) j‖ = 1 :=
      (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
    rw [hunit, one_mul] at hcs
    refine hcs.trans ?_
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2 ≤ (L : ℝ) * (C j) ^ 2 := by
      calc
        ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin L, (C j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hij : ‖M i j‖ ≤ C j := hM i j
              simpa [f] using pow_le_pow_left₀ (norm_nonneg _) hij 2
        _ = (L : ℝ) * (C j) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((L : ℝ) * (C j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * Real.sqrt ((C j) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg L) _
      _ = Real.sqrt L * C j := by rw [Real.sqrt_sq (hC j)]
  have hpd := projected_determinant b f hd (fun j ↦ Real.sqrt L * C j) hproj
  rw [hdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpd
  exact hpd

/-- Archimedean determinant bound at an infinite place `v` in terms of the
affine column suprema. -/
theorem infinitePlace_det_le {K : Type*} [Field K] [NumberField K] {L : ℕ}
    (v : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ (Real.sqrt L) ^ L * ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det]
  refine hadamard_det_norm_le (v.embedding.mapMatrix A)
    (fun j ↦ ⨆ i, v (affineLift (fun r ↦ A r j) i))
    (fun j ↦ iSup_affineLift_nonneg v.val _) (fun i j ↦ ?_)
  change ‖v.embedding (A i j)‖ ≤ _
  rw [InfinitePlace.norm_embedding_eq]
  exact apply_le_iSup_affineLift v.val (fun r ↦ A r j) i

end ArchimedeanHadamard

section FinitePlaces

variable {K : Type*} [Field K] [NumberField K]

lemma finitePlace_finset_sum_le {α : Type*} (v : FinitePlace K) (s : Finset α)
    (g : α → K) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ a ∈ s, v (g a) ≤ B) :
    v (∑ a ∈ s, g a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)))

/-- Nonarchimedean determinant bound at a finite place `v` by the ultrametric
inequality on the Leibniz expansion. -/
theorem finitePlace_det_le {L : ℕ} (v : FinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [Matrix.det_apply]
  have hprod_nonneg : 0 ≤ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
    Finset.prod_nonneg fun j _ ↦ iSup_affineLift_nonneg v.val _
  refine finitePlace_finset_sum_le v Finset.univ _ _ hprod_nonneg fun σ _ ↦ ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ j : Fin L, A (σ j) j) = v (∏ j : Fin L, A (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, map_prod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ apply_nonneg v.val _)
    (fun j _ ↦ apply_le_iSup_affineLift v.val (fun r ↦ A r j) (σ j))

/-- Global finite-place product bound for a nonzero determinant. -/
theorem finprod_finitePlace_det_le {L : ℕ} (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    (∏ᶠ v : FinitePlace K, v A.det) ≤
      ∏ j, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  have hsupp : ∀ j : Fin L,
      Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift (fun r ↦
        A r j) i)) :=
    fun j ↦ hasFiniteMulSupport_iSup_affineLift (fun r ↦ A r j)
  have hprod_supp :
      Function.HasFiniteMulSupport
        (fun v : FinitePlace K ↦ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) :=
    Function.HasFiniteMulSupport.prod hsupp Finset.univ
  calc
    (∏ᶠ v : FinitePlace K, v A.det)
        ≤ ∏ᶠ v : FinitePlace K, ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hA)
            (fun v ↦ apply_nonneg v.val _) hprod_supp (fun v ↦ finitePlace_det_le v A)
    _ = ∏ j : Fin L, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_prod_comm Finset.univ _ (fun j _ ↦ hsupp j)

end FinitePlaces

section ProductFormulaLower

variable {K : Type*} [Field K] [NumberField K]

private lemma sqrt_pow_mul_eq_exp (L m : ℕ) :
    ((Real.sqrt L) ^ L) ^ m = Real.exp ((m : ℝ) / 2 * (L : ℝ) * Real.log L) := by
  by_cases hL : L = 0
  · simp [hL]
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le, Real.rpow_def_of_pos hLpos]
    congr 1
    ring

open scoped Classical in
/-- Product over all places other than the distinguished infinite place `w`,
bounded by the Hadamard factor and the relative affine heights of the columns. -/
theorem other_places_det_le {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) :
    (∏ v ∈ univ.erase w, v A.det ^ v.mult) * (∏ᶠ v : FinitePlace K, v A.det) ≤
      Real.exp (((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
        ∑ j, relAffLogHeight (fun i ↦ A i j)) := by
  classical
  have hsum_mult : ∑ v ∈ univ.erase w, v.mult = Module.finrank ℚ K - w.mult := by
    have h := Finset.sum_erase_add (univ : Finset (InfinitePlace K)) (fun v ↦ v.mult) (mem_univ w)
    rw [InfinitePlace.sum_mult_eq] at h
    omega
  have harch :
      ∏ v ∈ univ.erase w, v A.det ^ v.mult ≤
        ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
          ∏ j : Fin L, ∏ v : InfinitePlace K, (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
    calc
      ∏ v ∈ univ.erase w, v A.det ^ v.mult
          ≤ ∏ v ∈ univ.erase w,
              ((Real.sqrt L) ^ L * ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult :=
            Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg v.val _) _)
              (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg v.val _) (infinitePlace_det_le v A) _)
      _ = (∏ v ∈ univ.erase w, ((Real.sqrt L) ^ L) ^ v.mult) *
            ∏ v ∈ univ.erase w, (∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v ∈ univ.erase w,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_mult]
            congr 1
            simp_rw [← Finset.prod_pow]
            exact Finset.prod_comm
      _ ≤ ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v : InfinitePlace K,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun v _ ↦
              pow_nonneg (iSup_affineLift_nonneg v.val _) _) fun j _ ↦ ?_
            have hsplit := Finset.prod_erase_mul (univ : Finset (InfinitePlace K))
              (fun v ↦ (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult) (mem_univ w)
            rw [← hsplit]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _)
              (one_le_pow₀ (one_le_iSup_affineLift w.val _))
  have hfin := finprod_finitePlace_det_le A hA
  have hfin_nonneg : 0 ≤ ∏ᶠ v : FinitePlace K, v A.det :=
    finprod_nonneg fun v ↦ apply_nonneg v.val _
  have hcomb := mul_le_mul harch hfin hfin_nonneg (by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _))
  refine hcomb.trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← mulAffHeight_eq]
  rw [sqrt_pow_mul_eq_exp, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [relAffLogHeight_eq_log_mulAffHeight, Real.exp_log (mulAffHeight_pos _)]

/-- Sharp determinant lower bound at a distinguished infinite place `w`,
expressed directly in Mathlib's relative logarithmic affine height
`relAffLogHeight` (`Height.logHeight ∘ affineLift`). -/
theorem det_distinguished_place_lower_rel {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    -(∑ j, relAffLogHeight (fun i ↦ A i j)) -
        ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  let H := ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
    ∑ j, relAffLogHeight (fun i ↦ A i j)
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hH : 0 ≤ H := by
    dsimp [H]
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ zero_le_relAffLogHeight _)
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hLlog
  have hlow := distinguished_place_lower w A.det hA H hH (other_places_det_le w A hA)
  dsimp [H] at hlow
  linarith

/-- Paper-normalized determinant lower bound at a distinguished infinite place
`w` for a number field `K` of degree `[K : ℚ] ≤ d`, using the absolute affine
height `absAffLogHeight` (`h_aff`). Keeps the paper's exact `(d / 2) * L * log L`
constant. -/
theorem det_distinguished_place_lower {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) (d : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) :
    -d * (∑ j, absAffLogHeight (fun i ↦ A i j)) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  have hrel := det_distinguished_place_lower_rel w A hA
  have hsum_eq :
      ∑ j : Fin L, relAffLogHeight (fun i ↦ A i j) =
        (Module.finrank ℚ K : ℝ) * ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) := by
    simp_rw [relAffLogHeight_eq_finrank_mul_abs, ← Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) :=
    Finset.sum_nonneg fun j _ ↦ zero_le_absAffLogHeight _
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hdeg : ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) ≤ d :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hd
  have hterm1 :
      (Module.finrank ℚ K : ℝ) * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) ≤
        d * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) :=
    mul_le_mul_of_nonneg_right hd hsum_nonneg
  have hterm2 :
      ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
        d / 2 * L * Real.log L := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdeg (by norm_num)) hLlog
  rw [hsum_eq] at hrel
  linarith

/-- Two-block specialization matching the determinant lower bound of Lemma 4 in
`paper/main.tex` and the `lower` hypothesis of `GammaMeasure.determinant_comparison`. -/
theorem lemma4_det_lower {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) (d Φ₀ Φ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d)
    (I₀ : Finset (Fin L))
    (h₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    -d * ((I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  classical
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans hd
  have hsplit :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) =
        (∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)) +
          (∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ I₀)]
  have hs0 : ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ (I₀.card : ℝ) * Φ₀ := by
    calc
      ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ I₀, Φ₀ := Finset.sum_le_sum h₀
      _ = (I₀.card : ℝ) * Φ₀ := by simp
  have hcard : ((univ \ I₀).card : ℝ) = (L : ℝ) - I₀.card := by
    have hle : I₀.card ≤ L := by
      simpa using Finset.card_le_univ I₀
    rw [Finset.card_sdiff_of_subset (subset_univ I₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hle]
  have hs1 : ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j) ≤ ((L : ℝ) - I₀.card) * Φ := by
    calc
      ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ univ \ I₀, Φ :=
            Finset.sum_le_sum fun j hj ↦ h₁ j (Finset.mem_sdiff.mp hj).2
      _ = ((univ \ I₀).card : ℝ) * Φ := by simp
      _ = ((L : ℝ) - I₀.card) * Φ := by rw [hcard]
  have hsum :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) ≤
        (I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ := by
    rw [hsplit]
    exact add_le_add hs0 hs1
  have hbase := det_distinguished_place_lower w A hA d hd
  nlinarith [mul_le_mul_of_nonneg_left hsum hd0]

end ProductFormulaLower

end GammaMeasure
