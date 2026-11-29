module
public import GammaOuterGrowth
public import GammaRowDimensions
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Arithmetic pivot columns at every derivative cutoff, viewed through the
same complex embedding used for the analytic Taylor errors. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset Submodule

def embeddedJet {K : Type*} [Field K] {L : ℕ} (φ : K →+* ℂ) :
    (Fin L → K) →ₛₗ[φ] EuclideanSpace ℂ (Fin L) where
  toFun v := WithLp.toLp 2 (fun i => φ (v i))
  map_add' a b := by ext i; exact map_add φ _ _
  map_smul' a b := by ext i; exact map_mul φ _ _

theorem ordered_embedded_minor {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (full : A.rank = L) :
    ∃ e : Fin L ↪o Fin N,
      (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin N), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  classical
  have allCols : span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.finrank_span_range_col] using full
  have pivot := ordered_jet_basis A.col allCols
  rw [show Module.finrank K (Fin L → K) = L by simp] at pivot
  obtain ⟨e,b,basis,prefixes⟩ := pivot
  refine ⟨e,?_,?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    convert b.linearIndependent using 1
    exact funext (fun j => (basis j).symm)
  · intro q i hq
    let S := span ℂ ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q})
    change A.col i ∈ S.comap (embeddedJet φ)
    have inc : span K (A.col '' {u : Fin N | u.val < q}) ≤ S.comap (embeddedJet φ) := by
      rw [← prefixes q]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      exact subset_span ⟨j,hj,rfl⟩
    exact inc (subset_span ⟨i,hq,rfl⟩)

/-- At a later pivot every strictly earlier raw column can be eliminated with
a linear combination using only earlier selected columns. -/
theorem pivot_prefix_sum {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (v : EuclideanSpace ℂ (Fin L))
    (hv : v ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j})) :
    ∃ c : Fin L → ℂ, ∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i)) = v := by
  apply (Submodule.mem_span_image_finset_iff_exists_fun' ..).mp
  refine (Submodule.span_le.mpr ?_ : span ℂ _ ≤ span ℂ _) hv
  rintro _ ⟨i,hi,rfl⟩
  have h := prefixes (e j).val i hi
  simpa [Set.Iio_def] using h

theorem pivot_initial_card {L N : ℕ} (e : Fin L ↪o Fin N) (cut : ℕ) :
    (univ.filter (fun j => (e j).val < cut)).card ≤ cut := by
  classical
  let S := univ.filter (fun j => (e j).val < cut)
  let f (j : S) : Fin cut := ⟨e j.val, (mem_filter.mp j.prop).2⟩
  have inj : Function.Injective f := by
    intro a b eqn
    apply Subtype.ext
    apply e.injective
    exact Fin.ext (congrArg (fun k : Fin cut => k.val) eqn)
  change S.card ≤ cut
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- Flattening the row and derivative indices puts every lower-order term
strictly before the pivot, including at transitions between two rows. -/
theorem lower_order_before {M T : ℕ} (r r' : Fin M) {l t : Fin T} (h : l < t) :
    finProdFinEquiv (l,r) < finProdFinEquiv (t,r') := by
  change r.val + M*l.val < r'.val + M*t.val
  have step := Nat.mul_le_mul_left M (show l.val+1 ≤ t.val from h)
  rw [Nat.mul_add,Nat.mul_one] at step
  omega

/-- The actual error is a single vector difference. Embedding the raw columns
turns the entrywise Cauchy estimate into the Euclidean estimate used in extrapolation. -/
theorem embedded_jet_error {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (raw : ℕ → Fin N) (weight : ℕ → ℂ)
    (t : ℕ) (v : EuclideanSpace ℂ (Fin L)) {B : ℝ} (hB : 0 ≤ B)
    (entry : ∀ i, ‖v i - ∑ l ∈ range (t + 1), weight l * φ (A i (raw l))‖ ≤ B) :
    ‖v - ∑ l ∈ range (t+1), weight l • embeddedJet φ (A.col (raw l))‖ ≤ Real.sqrt L * B := by
  apply (euclidean_norm_of_component_bounds _ hB ?_).trans_eq (by simp)
  intro i
  change ‖EuclideanSpace.projₗ i (v - _)‖ ≤ B
  simp only [map_sub,map_sum,map_smul]
  exact entry i

theorem initial_jet_representation {L N : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin L))
    (e : Fin L ↪o Fin N) (cut t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ)
    (prefixes : ∀ i : Fin N, i.val < cut → f i ∈ span ℂ
      ((f ∘ e) '' {j | (e j).val < cut})) (lower : ∀ l ≤ t, (idx l).val < cut)
    (v : EuclideanSpace ℂ (Fin L)) {B : ℝ}
    (err : ‖v - ∑ l ∈ range (t+1), weight l • f (idx l)‖ ≤ B) :
    ∃ w ∈ span ℂ ((f ∘ e) '' {j | (e j).val < cut}), ‖v-w‖ ≤ B := by
  refine ⟨_,Submodule.sum_mem _ ?_,err⟩
  exact fun l hl => Submodule.smul_mem _ _ (prefixes _ (lower _ (by simpa using hl)))

theorem late_jet_representation {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ) (v : EuclideanSpace ℂ (Fin L))
    {B : ℝ} (pivot : idx t = e j) (lower : ∀ l < t, idx l < e j)
    (err : ‖v - ∑ l ∈ range (t + 1), weight l • embeddedJet φ (A.col (idx l))‖ ≤ B) :
    ∃ c : Fin L → ℂ, ∃ residual : EuclideanSpace ℂ (Fin L), ‖residual‖ ≤ B ∧
      v = (∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i))) +
        weight t • embeddedJet φ (A.col (e j)) + residual := by
  let w := ∑ l ∈ range t, weight l • embeddedJet φ (A.col (idx l))
  have hw : w ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j}) := by
    apply Submodule.sum_mem
    exact fun l hl => Submodule.smul_mem _ _ (subset_span ⟨_,lower _ (mem_range.mp hl),rfl⟩)
  obtain ⟨c,dec⟩ := pivot_prefix_sum φ A e prefixes j w hw
  refine ⟨c,_,err,?_⟩
  rw [dec,Finset.sum_range_succ,pivot]
  abel

/-- Put Taylor order first and row number second. The transpose switches from
the full-rank coefficient matrix to the column convention of the determinant. -/
def jetMatrixByOrder {K : Type*} {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  A.transpose.submatrix finProdFinEquiv.symm (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

theorem jetMatrixByOrder_rank {K : Type*} [Field K] {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    (jetMatrixByOrder A).rank = A.rank := by
  rw [jetMatrixByOrder,Matrix.rank_submatrix,Matrix.rank_transpose]

theorem square_pivot_columns {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β : K) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    let A := jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
      squareRawJet (rows j.1) β α k.1 k.2 (j.2 : Fin T)))
    ∃ e : Fin ((a+1)*(b+1)) ↪o Fin (T*M), (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin (T*M)), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  intro A
  apply ordered_embedded_minor
  exact (jetMatrixByOrder_rank _).trans (square_raw_rank φ rows hr α β hβ hm cutoff)

theorem hex_pivot_columns {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β ε : K) (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    let A := jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
      hexRawJet (rows j.1) ε β α k.1 k.2 (j.2 : Fin T)))
    ∃ e : Fin ((a+1)*(b+1)) ↪o Fin (T*M), (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin (T*M)), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  intro A
  apply ordered_embedded_minor
  exact (jetMatrixByOrder_rank _).trans (hex_raw_rank φ rows hr α β ε hε hβ hm cutoff)

end GammaMeasure
