module
public import GammaLocalContact
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# An elliptic norm bound for the resultant

The coordinate ring of a Weierstrass curve is free of rank two over K[x].
Its norm gives the exact dimension of a nonzero principal quotient. A local
parameter in the image suffices to compare this dimension with a jet order.
-/

@[expose] public section
namespace GammaMeasure
noncomputable section
open PowerSeries Finset
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- Elements with pole order at most d at infinity, expressed by the
degree of the quadratic norm. This definition also includes zero. -/
def poleBound (d : ℕ) (r : W.CoordinateRing) : Prop :=
  (Algebra.norm (Polynomial K) r).degree ≤ d

theorem pole_zero (d : ℕ) : poleBound W d 0 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : Polynomial K) (0 : Polynomial K)
  simpa [poleBound] using h.le.trans (show max (2 • (0 : Polynomial K).degree)
      (2 • (0 : Polynomial K).degree + 3) ≤ (d : WithBot ℕ) by simp)

theorem pole_one : poleBound W 0 1 := by simp [poleBound]

theorem pole_add {p q : W.CoordinateRing} {d : ℕ}
    (hp : poleBound W d p) (hq : poleBound W d q) : poleBound W d (p+q) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  obtain ⟨c,e,rfl⟩ := CoordinateRing.exists_smul_basis_eq q
  have comb : (a • (1 : W.CoordinateRing) + b • CoordinateRing.mk W Polynomial.X) +
      (c • 1 + e • CoordinateRing.mk W Polynomial.X) =
      (a+c) • 1 + (b+e) • CoordinateRing.mk W Polynomial.X := by
    rw [add_smul,add_smul]; abel
  rw [comb]
  simp only [poleBound,CoordinateRing.degree_norm_smul_basis,max_le_iff] at hp hq ⊢
  constructor
  · grw [Polynomial.degree_add_le]
    rcases le_total a.degree c.degree with h | h
    · simpa [max_eq_right h] using hq.1
    · simpa [max_eq_left h] using hp.1
  · grw [Polynomial.degree_add_le]
    rcases le_total b.degree e.degree with h | h
    · simpa [max_eq_right h] using hq.2
    · simpa [max_eq_left h] using hp.2

theorem pole_mul {p q : W.CoordinateRing} {a b : ℕ}
    (hp : poleBound W a p) (hq : poleBound W b q) : poleBound W (a+b) (p*q) := by
  unfold poleBound at *
  rw [map_mul, Polynomial.degree_mul, Nat.cast_add]
  exact add_le_add hp hq

theorem pole_neg {p : W.CoordinateRing} {d : ℕ} (hp : poleBound W d p) :
    poleBound W d (-p) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  rw [neg_add,← neg_smul,← neg_smul]
  simpa only [poleBound,CoordinateRing.degree_norm_smul_basis,Polynomial.degree_neg] using hp

theorem pole_det {m : ℕ} (A : Matrix (Fin m) (Fin m) W.CoordinateRing) (d : Fin m → ℕ)
    (bound : ∀ i j, poleBound W (d j) (A i j)) : poleBound W (∑ i, d i) A.det := by
  classical
  have terms (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
      poleBound W (∑ j ∈ s, d j) (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simpa using pole_one W
    | insert j s hj ih => simpa [hj] using pole_mul W (bound (σ j) j) ih
  rw [Matrix.det_apply]
  apply sum_induction _ (fun z ↦ poleBound W (∑ i, d i) z) (fun _ _ ↦ pole_add W) (pole_zero W _)
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using terms σ univ
  · simpa [h] using pole_neg W (terms σ univ)

/-- Each of the m left columns uses coefficients of g; each of the n
right columns uses coefficients of f. -/
theorem elliptic_resultant_pole (f g : Polynomial W.CoordinateRing) (m n a b : ℕ)
    (hf : ∀ j, poleBound W a (f.coeff j)) (hg : ∀ j, poleBound W b (g.coeff j)) :
    poleBound W (m*b+n*a) (f.resultant g m n) := by
  let d (j : Fin (m+n)) := Fin.addCases (m := m) (n := n) (motive := fun _ ↦ ℕ) (fun _ ↦
    b) (fun _ ↦ a) j
  have sumd : ∑ i, d i = m*b+n*a := by simp [d, Fin.sum_univ_add]
  rw [← sumd,Polynomial.resultant]
  apply pole_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_left]
    split <;> first | apply hg | apply pole_zero
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_right]
    split <;> first | apply hf | apply pole_zero

/-- Bound a local order by the degree of the norm, including at a
ramification point of the x projection. Either coordinate may supply u. -/
theorem elliptic_order_le_norm (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u r : W.CoordinateRing) (hu : φ u = X) (hr : r ≠ 0) (n : ℕ)
    (ord : X ^ n ∣ φ r) : n ≤ (Algebra.norm (Polynomial K) r).natDegree := by
  classical
  let I : Ideal W.CoordinateRing := Ideal.span {r}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hr
  let basis := CoordinateRing.basis W
  let : Module.Finite K (W.CoordinateRing ⧸ I) :=
    Module.Finite.equiv (I.quotientEquivDirectSum K basis hI).symm
  let jets : W.CoordinateRing →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i : Fin n ↦ (coeff i).comp φ.toLinearMap
  have ker : I.restrictScalars K ≤ LinearMap.ker jets := by
    intro v hv
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (show v ∈ I from hv)
    funext i
    change coeff i (φ (r*s)) = 0
    rw [map_mul]
    exact X_pow_dvd_iff.mp (ord.mul_right _) i i.isLt
  let L := (I.restrictScalars K).liftQ jets ker
  have surj : Function.Surjective L := by
    intro a
    refine ⟨Submodule.Quotient.mk (∑ j : Fin n, algebraMap K _ (a j) * u^j.val), ?_⟩
    funext i
    change coeff i (φ _) = a i
    simp only [map_sum,map_mul, AlgHom.commutes,map_pow,hu, PowerSeries.algebraMap_apply,
      coeff_C_mul, coeff_X_pow]
    simp [Fin.val_inj, mul_ite]
  let E := Submodule.Quotient.restrictScalarsEquiv K I
  have h := LinearMap.finrank_le_finrank_of_surjective (f := L.comp E.symm.toLinearMap)
    (surj.comp E.symm.surjective)
  rw [← finrank_quotient_span_eq_natDegree_norm basis hr]
  simpa [Module.finrank_fintype_fun_eq_card, I] using h

/-- Local orders summed over the prescribed parallel germs are bounded by the
pole degree of the Sylvester determinant on the elliptic curve. -/
theorem elliptic_parallel_budget [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (m n a b M : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (cf : ∀ j, poleBound W a (f.coeff j)) (cg : ∀ j, poleBound W b (g.coeff j))
    (hne : f.resultant g m n ≠ 0) (hm : M ≤ m + n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ (f.map φ.toRingHom).eval (z i))
    (h₂ : ∀ i, X ^ e i ∣ (g.map φ.toRingHom).eval (z i)) :
    ∑ i, e i ≤ m*b+n*a := by
  have ord := resultant_germ_orders _ _ m n M hm (Polynomial.natDegree_map_le.trans hf)
      (Polynomial.natDegree_map_le.trans hg) z e hz h₁ h₂
  rw [Polynomial.resultant_map_map] at ord
  have first := elliptic_order_le_norm W φ u _ hu hne _ ord
  exact first.trans (Polynomial.natDegree_le_of_degree_le (elliptic_resultant_pole W f g m n a b
      cf cg))

/-- The bound for one nonvertical factor, for any number of rows. Only
the rows meeting the factor enter the determinant. The formal derivative
can be multiplied by a series, to allow a change of local parameter. -/
theorem elliptic_factor_contact [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (a b M : ℕ) (hf : f.natDegree ≤ b) (hg : g.natDegree ≤ b)
    (cf : ∀ j, poleBound W (2 * a) (f.coeff j))
    (cg : ∀ j, poleBound W (2 * a + 2) (g.coeff j)) (hne : f.resultant g b b ≠ 0)
    (z : Fin M → K⟦X⟧) (l : Fin M → ℕ) (s : Fin M → K⟦X⟧)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (special : (f.map φ.toRingHom).map constantCoeff ≠ 0)
    (hit : ∀ i, X ^ l i ∣ (f.map φ.toRingHom).eval (z i))
    (chain : ∀ i, (g.map φ.toRingHom).eval (z i) =
      derivative ((f.map φ.toRingHom).eval (z i)) * s i) :
    ∑ i, l i ≤ 4*a*b+2*b+min M b := by
  classical
  let P := (f.map φ.toRingHom).map constantCoeff
  have hP : P ≠ 0 := special
  let c := fun i ↦ constantCoeff (z i)
  have hb : P.natDegree ≤ b := Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_map_le.trans hf)
  have meets (i) (pos : 0 < l i) : P.eval (c i) = 0 := by
    rw [show P.eval (c i) = constantCoeff ((f.map φ.toRingHom).eval (z i)) by
      simp [P, c, Polynomial.eval_map, Polynomial.eval₂_at_apply]]
    simpa using X_pow_dvd_iff.mp (hit i) 0 pos
  let Z := univ.filter fun i : Fin M ↦ 0 < l i
  have sub : Z.image c ⊆ P.roots.toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cnt := (card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hz] at cnt
  have size : Fintype.card ↥Z ≤ b+b := by
    rw [Fintype.card_coe]
    exact (cnt.trans (P.card_roots'.trans hb)).trans (by omega)
  let E := (Fintype.equivFin ↥Z).symm
  let idx := fun i ↦ (E i).val
  let e := fun i ↦ l i - 1
  have bound := elliptic_parallel_budget W φ u hu f g b b (2*a) (2*a+2) _ hf hg cf cg hne size
      (z ∘ idx) (e ∘ idx) (hz.comp (Subtype.val_injective.comp E.injective))
      (fun i ↦ (pow_dvd_pow X (Nat.sub_le _ _)).trans (hit (idx i))) (by
        intro i
        change X ^ (l (idx i) - 1) ∣ _
        simp only [Function.comp_apply, chain]
        apply Dvd.dvd.mul_right
        apply derivative_contact
        have hp := (mem_filter.mp (E i).property).2
        convert hit (idx i) using 1
        simp [idx, Nat.sub_add_cancel (show 1 ≤ l (E i).val from hp)])
  have eq : ∑ i, (e ∘ idx) i = ∑ i, e i := by
    calc
      _ = ∑ i : ↥Z, e i.val := E.sum_comp _
      _ = ∑ i ∈ Z, e i := sum_attach Z e
      _ = ∑ i, e i := sum_subset (subset_univ _) (by
        intro i _ hi; have hh : l i = 0 := by simpa [Z] using hi
        simp [e, hh])
  rw [eq] at bound
  apply contact_budget_of_intersections M a b c hz P special hb l e meets (fun _ ↦ le_rfl)
  convert bound using 1
  ring

end
end GammaMeasure
