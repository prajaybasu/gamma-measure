module
public import GammaMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Parallel-germ contact in the few-row rank estimate

Restriction to a formal leaf turns the two local equations into a series and
its derivative. Their intersection therefore maps onto the first n Taylor
coefficients whenever the original series has order at least n + 1.
-/

@[expose] public section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section

theorem derivative_contact {K : Type*} [Field K] (F : K⟦X⟧) (n : ℕ)
    (h : X ^ (n + 1) ∣ F) : X ^ n ∣ derivative F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_derivative, X_pow_dvd_iff.mp h (j + 1) (by omega), zero_mul]

/-- Lower bound for the dimension of the local intersection algebra.
Surjectivity is needed only along the chosen formal parameter. -/
theorem intersection_contact {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (φ : R →ₐ[K] K⟦X⟧) (onto : Function.Surjective φ) (Q DQ : R) (n : ℕ)
    (contact : X ^ (n + 1) ∣ φ Q) (chain : φ DQ = derivative (φ Q))
    [Module.Finite K (R ⧸ Ideal.span {Q, DQ})] :
    n ≤ Module.finrank K (R ⧸ Ideal.span {Q, DQ}) := by
  let I : Ideal R := Ideal.span {Q, DQ}
  let J : Ideal K⟦X⟧ := Ideal.span {X ^ n}
  let g := (Ideal.Quotient.mkₐ K J).comp φ
  have hk : I ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow X (by omega : n ≤ n + 1)).trans contact)
    · obtain rfl := Set.mem_singleton_iff.mp hv
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr (chain ▸ derivative_contact _ n contact)
  let h := Ideal.Quotient.liftₐ I g hk
  have hh : Function.Surjective h := by
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mkₐ_surjective K J y
    obtain ⟨v, rfl⟩ := onto u
    exact ⟨Ideal.Quotient.mk I v, rfl⟩
  let jets : K⟦X⟧ →ₗ[K] (Fin n → K) := LinearMap.pi fun i : Fin n ↦ coeff i
  have hj : J.restrictScalars K ≤ LinearMap.ker jets := by
    intro f hf
    apply funext; intro i
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (show f ∈ J from hf)) i i.isLt
  let trunc := (J.restrictScalars K).liftQ jets hj
  have ht : Function.Surjective trunc := by
    intro u
    let f := PowerSeries.mk (fun j ↦ if hj : j < n then u ⟨j,hj⟩ else 0)
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    ext i
    change coeff i f = u i
    simp [f]
  let L := trunc.comp h.toLinearMap
  have hl := LinearMap.finrank_le_finrank_of_surjective (f := L) (ht.comp hh)
  simpa [Module.finrank_fintype_fun_eq_card, I] using hl

/-- A nonzero period increment gives infinitely many distinct vertical values. -/
theorem shift_orbit_root_obstruction {K : Type*} [Field K] [CharZero K]
    (c Δ : K) (hΔ : Δ ≠ 0) (P : Polynomial K)
    (zeros : ∀ m : ℕ, P.eval (c + m * Δ) = 0) : P = 0 := by
  classical
  by_contra hP
  have inj : Function.Injective (fun m : ℕ ↦ c + (m : K) * Δ) := by
    intro x y h
    exact_mod_cast mul_right_cancel₀ hΔ (add_left_cancel h)
  have hf := P.roots.toFinset.finite_toSet
  apply (Set.infinite_range_of_injective inj)
  apply hf.subset
  rintro _ ⟨m, rfl⟩
  simpa [Polynomial.mem_roots hP] using zeros m

/-- Only roots of the nonzero vertical specialization can contribute the
one lost order per germ in the intersection estimate. -/
theorem contact_budget_of_intersections {K : Type*} [Field K] (M a b : ℕ)
    (c : Fin M → K) (hc : Function.Injective c)
    (P : Polynomial K) (hP : P ≠ 0) (hb : P.natDegree ≤ b)
    (l e : Fin M → ℕ) (meets : ∀ i, 0 < l i → P.eval (c i) = 0)
    (localBound : ∀ i, l i - 1 ≤ e i) (total : ∑ i, e i ≤ 4 * a * b + 2 * b) :
    ∑ i, l i ≤ 4*a*b + 2*b + min M b := by
  classical
  let Z := univ.filter (fun i : Fin M ↦ 0 < l i)
  have image : Z.image c ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cardRoots := (card_le_card image).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hc] at cardRoots
  have hz : Z.card ≤ min M b := le_min (by simpa using card_le_univ Z)
    (cardRoots.trans (P.card_roots'.trans hb))
  have h : ∑ i, l i ≤ ∑ i : Fin M, (e i + if i ∈ Z then 1 else 0) := by
    apply sum_le_sum; intro i _
    by_cases h : i ∈ Z
    · simp [h]; have := localBound i; omega
    · have hi : l i = 0 := by simpa [Z] using h
      simp [hi]
  simp only [sum_add_distrib] at h
  have cnt : (∑ i : Fin M, if i ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
  rw [cnt] at h
  exact h.trans (Nat.add_le_add total hz)

/-- Simultaneous divisibility of all rows adds in the determinant. -/
theorem det_row_orders {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (π : R) (e : Fin m → ℕ) (h : ∀ i j, π ^ e i ∣ A i j) : π ^ (∑ i, e i) ∣ A.det := by
  classical
  choose B eq using h
  have ha : A = Matrix.of (fun i j ↦ π ^ e i * B i j) := Matrix.ext fun i j ↦ eq i j
  rw [ha]
  change π ^ (∑ i, e i) ∣ (Matrix.of (fun i j ↦ π ^ e i * (Matrix.of B) i j)).det
  rw [Matrix.det_mul_column, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- Testing polynomial columns at distinct series values preserves their
determinant up to a unit. Each evaluation divides out its own contact order. -/
theorem evaluated_columns_contact {K : Type*} [Field K] {m : ℕ}
    (P : Fin m → Polynomial K⟦X⟧) (z : Fin m → K⟦X⟧) (e : Fin m → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (deg : ∀ j, (P j).degree < m) (hit : ∀ i j, X ^ e i ∣ (P j).eval (z i)) :
    X ^ (∑ i, e i) ∣ (Matrix.of fun (i j : Fin m) ↦ (P j).coeff i).det := by
  classical
  let A := Matrix.of fun (i j : Fin m) ↦ (P j).coeff i
  have unit : IsUnit (Matrix.vandermonde z).det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have hm : constantCoeff.mapMatrix (Matrix.vandermonde z) =
        Matrix.vandermonde (fun i ↦ constantCoeff (z i)) := by ext; simp [Matrix.vandermonde]
    rw [hm]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  apply unit.dvd_mul_left.mp
  rw [← Matrix.det_mul]
  apply det_row_orders
  intro i j
  change X ^ e i ∣ ∑ k : Fin m, (z i)^k.val * (P j).coeff k.val
  by_cases hp : P j = 0
  · simp [hp]
  have hdeg : (P j).natDegree < m := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (deg j)
  have hv := hit i j
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range] at hv
  simpa only [mul_comm] using hv

/-- Equivalent column description of the Sylvester matrix. This avoids
having to reason about its zero padding when evaluating the columns. -/
theorem sylvester_coeff_columns {R : Type*} [CommRing R] (f g : Polynomial R)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    f.sylvester g m n = Matrix.of (fun (i j : Fin (m+n)) ↦
      (j.addCases (fun k ↦ g * Polynomial.X ^ k.val)
        (fun k ↦ f * Polynomial.X ^ k.val) : Polynomial R).coeff i) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm

/-- Simultaneous vanishing at distinct vertical centres gives a lower bound
on the order of the resultant, including when a leading coefficient vanishes
at the base point. Degrees m and n are upper bounds. -/
theorem resultant_parallel_contact {K : Type*} [Field K] (f g : Polynomial K⟦X⟧)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin (m + n) → K⟦X⟧) (e : Fin (m + n) → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  rw [Polynomial.resultant, sylvester_coeff_columns f g m n hf hg]
  apply evaluated_columns_contact _ z e hz
  · intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      by_cases h : g = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
    | right j =>
      simp only [Fin.addCases_right]
      by_cases h : f = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
  · intro i j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₂ i) _
    | right j =>
        simpa only [Fin.addCases_right, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₁ i) _


/-- Extra evaluation nodes carry order zero. Appending them keeps the total
order and leaves every prescribed germ untouched. -/
theorem pad_contact_nodes {K : Type*} [Field K] [Infinite K] {M N : ℕ} (h : M ≤ N)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (P : K⟦X⟧ → ℕ → Prop) (hit : ∀ i, P (z i) (e i)) (zero : ∀ w, P w 0) :
    ∃ (w : Fin N → K⟦X⟧) (n : Fin N → ℕ), Function.Injective (fun i ↦ constantCoeff (w i)) ∧
      (∑ i, n i) = ∑ i, e i ∧ ∀ i, P (w i) (n i) := by
  classical
  induction N, h using Nat.le_induction with
  | base => exact ⟨z, e, hz, rfl, hit⟩
  | succ k _ ih =>
    obtain ⟨w, v, hw, hsum, hp⟩ := ih
    obtain ⟨c, hc⟩ := (Set.finite_range (fun i ↦ constantCoeff (w i))).exists_notMem
    refine ⟨Fin.snoc w (C c), Fin.snoc v 0, ?_, ?_, ?_⟩
    · have eq : (fun i ↦ constantCoeff (Fin.snoc (α := fun _ ↦ K⟦X⟧) w (C c) i)) =
          Fin.snoc (fun i ↦ constantCoeff (w i)) c := by
        funext i; induction i using Fin.lastCases <;> simp
      rw [eq]; exact Fin.snoc_injective_iff.mpr ⟨hw, hc⟩
    · simpa [Fin.sum_univ_castSucc] using hsum
    · intro i; induction i using Fin.lastCases with
      | last => simpa using zero (C c)
      | cast i => simpa using hp i

theorem resultant_germ_orders {K : Type*} [Field K] [Infinite K] (f g : Polynomial K⟦X⟧)
    (m n M : ℕ) (hm : M ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  obtain ⟨w, n', hconst, hsum, hval⟩ := pad_contact_nodes hm z e hz
    (fun w r ↦ X ^ r ∣ f.eval w ∧ X ^ r ∣ g.eval w)
    (fun i ↦ ⟨h₁ i, h₂ i⟩) (by simp)
  rw [← hsum]
  exact resultant_parallel_contact f g m n hf hg w n' hconst (fun i ↦ (hval i).1) (fun i ↦
    (hval i).2)

end
end GammaMeasure
