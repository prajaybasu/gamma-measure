module
public import GammaPlaceHeight
public import GammaDiskInterpolation
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
namespace GammaMeasure

open Finset NumberField InnerProductSpace
open scoped ContDiff

/-- In a normalized Taylor jet, terms from earlier columns disappear under
the new Gram–Schmidt functional. Only the scalar jet and its error contribute
to the projected length of the new column. -/
theorem projected_jet_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (c : Fin L → ℂ) (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    let u := gramSchmidtOrthonormalBasis hd f j
    ‖inner ℂ u (f j)‖ ≤ ‖inner ℂ u jet‖ + ‖err‖ := by
  intro u
  have early : inner ℂ u (∑ i ∈ Iio j, c i • f i) = 0 := by
    rw [inner_sum]
    apply sum_eq_zero
    intro i hi
    rw [inner_smul_right, gramSchmidtOrthonormalBasis_inv_triangular hd f (mem_Iio.mp hi),
      mul_zero]
  have rel : diagonal * inner ℂ u (f j) = inner ℂ u jet - inner ℂ u err := by
    rw [identity, inner_add_right, inner_add_right, early, zero_add, inner_smul_right]
    abel
  have unit : ‖u‖ = 1 := (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
  have rest := norm_inner_le_norm (𝕜 := ℂ) u err
  rw [unit, one_mul] at rest
  calc
    ‖inner ℂ u (f j)‖ ≤ ‖diagonal‖ * ‖inner ℂ u (f j)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hdiag
    _ = ‖inner ℂ u jet - inner ℂ u err‖ := by rw [← norm_mul, rel]
    _ ≤ ‖inner ℂ u jet‖ + ‖inner ℂ u err‖ := norm_sub_le _ _
    _ ≤ ‖inner ℂ u jet‖ + ‖err‖ := add_le_add le_rfl rest

/-- If the node's unit circle lies in the interpolation disk, Cauchy's
estimate bounds the normalized jet without a factorial loss. -/
theorem normalized_jet_at_node {F : ℂ → ℂ} {z : ℂ} {R B : ℝ} (t : ℕ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (onDisk : ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ B) :
    ‖iteratedDeriv t F z / (t.factorial : ℂ)‖ ≤ B := by
  have circle (w : ℂ) (hw : w ∈ Metric.sphere z 1) : ‖F w‖ ≤ B := by
    have dist : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    apply onDisk
    calc
      ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have bound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t
    (by norm_num : (0 : ℝ) < 1) analytic circle
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using bound

/-- Turn a scalar interpolation bound on the disk into the projected-column
bound used by the determinant, including the approximation error of the jet. -/
theorem projected_column_from_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L) (c : Fin L → ℂ)
    (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err)
    (F : ℂ → ℂ) (z : ℂ) (t : ℕ) (R decay outer δ gain initial last : ℝ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (interp : ∀ w : ℂ, ‖w‖ ≤ R →
      ‖F w‖ ≤ Real.sqrt L * (decay * outer + δ * gain * initial))
    (residual : ‖err‖ ≤ Real.sqrt L * δ * last)
    (scalarJet : inner ℂ (gramSchmidtOrthonormalBasis hd f j) jet =
      iteratedDeriv t F z / (t.factorial : ℂ)) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis hd f j) (f j)‖ ≤
      Real.sqrt L * (decay * outer + δ * (gain * initial + last)) := by
  have projected := projected_jet_error f hd j c diagonal jet err hdiag identity
  dsimp only at projected
  rw [scalarJet] at projected
  have bound := add_le_add (normalized_jet_at_node t analytic node interp) residual
  apply (projected.trans bound).trans_eq
  ring

/-- Compare the two determinant estimates for the same ordered columns at the
chosen embedding. The analytic input is a bound on each projected length.
The cap on the initial block gives the extrapolation factor cap / (L - cap). -/
theorem extrapolation_at_embedding {K : Type*} [Field K] [NumberField K]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I : Finset (Fin L)) (hr : I.card ≤ cap) (hcap : cap < L) (d Φ₀ Φ ρ B : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ) (hB : 0 < B)
    (h₀ : ∀ j ∈ I, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let g := gramSchmidtOrthonormalBasis (show Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) =
      Fintype.card (Fin L) by simp) f
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j, ‖inner ℂ (g j) (f j)‖ ≤ Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) →
      Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤ B := by
  classical
  intro f g q projected
  let w := InfinitePlace.mk φ
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  have mat : b.toBasis.toMatrix f = φ.mapMatrix A := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have det : ‖b.toBasis.det f‖ = w A.det := by
    rw [b.toBasis.det_apply, mat, ← RingHom.map_det, InfinitePlace.apply]
  have bound := projected_determinant b f (by simp) _ projected
  rw [det] at bound
  have hl : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le cap).trans_lt hcap
  have pos : 0 < w A.det := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr hA)
  have budget (j : Fin L) : 0 < Real.sqrt L * (if j ∈ I then Real.exp ρ else B) := by
    apply mul_pos (Real.sqrt_pos.mpr hl)
    split <;> positivity
  have upper := Real.log_le_log pos bound
  rw [Real.log_prod (fun j _ ↦ (budget j).ne')] at upper
  have logs (j : Fin L) :
      Real.log (Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) =
      Real.log L / 2 + (if j ∈ I then ρ else Real.log B) := by
    by_cases hj : j ∈ I
    · rw [ite_eq_left hj, ite_eq_left hj,
        Real.log_mul (Real.sqrt_pos.mpr hl).ne' (Real.exp_ne_zero _),
        Real.log_exp, Real.log_sqrt hl.le]
    · rw [ite_eq_right hj, ite_eq_right hj, Real.log_mul (Real.sqrt_pos.mpr hl).ne' hB.ne',
        Real.log_sqrt hl.le]
  simp_rw [logs] at upper
  rw [Finset.sum_add_distrib, Finset.sum_ite] at upper
  have filt : univ.filter (fun j : Fin L ↦ j ∈ I) = I := by ext; simp
  have comp : univ.filter (fun j : Fin L ↦ j ∉ I) = Iᶜ := by ext; simp
  have hcard : I.card ≤ L := hr.trans hcap.le
  simp only [filt, comp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    card_compl, Nat.cast_sub hcard] at upper
  have hrc : (I.card : ℝ) ≤ cap := by exact_mod_cast hr
  have hcl : (cap : ℝ) < L := by exact_mod_cast hcap
  have qq : (I.card : ℝ) ≤ q * ((L : ℝ) - I.card) := by
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hcl)]
    nlinarith [mul_le_mul_of_nonneg_right hrc hl.le]
  apply determinant_comparison L I.card d Φ₀ Φ ρ (Real.log L) (Real.log (w A.det)) B q
    (hrc.trans_lt hcl) ((Nat.cast_nonneg _).trans hd) hΦ₀ hρ
    (Real.log_nonneg (by exact_mod_cast (Nat.zero_le cap).trans_lt hcap)) hB qq
    (lemma4_det_lower w A hA d Φ₀ Φ hd I h₀ h₁)
  linarith

/-- Version at Mathlib's chosen representative of an infinite place. -/
abbrev extrapolation_of_projected_lengths {K : Type*} [Field K] [NumberField K]
    {L cap : ℕ} (w : InfinitePlace K) := @extrapolation_at_embedding K _ _ L cap w.embedding

/-- Normalized Taylor coefficients of a vector function commute with a
continuous complex-linear functional. -/
theorem normalized_jet_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E →L[ℂ] ℂ) (F : ℂ → E) (smooth : ContDiff ℂ ∞ F) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (u ∘ F) z / (t.factorial : ℂ) =
      u ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F z) := by
  have commute (n : ℕ) : iteratedDeriv n (u ∘ F) = u ∘ iteratedDeriv n F := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
      funext x
      have hd := smooth.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
      exact (u.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv
  rw [commute, Function.comp_apply, map_smul]
  simp [div_eq_inv_mul]

/-- Lemma 5 applied to the Gram–Schmidt functional of a late column. The
data are bounds on the original vector function and its actual vector jets.
An initial jet may be approximated by any vector in the preceding span. -/
theorem projected_column_of_disk_jets {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {L : ℕ}
    (f : Fin L → E) (dim : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → E) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁)
    (initial : ∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' Set.Iio j),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀)
    (a : ι) (ha : a ∈ I) (t : ℕ) (c : Fin L → ℂ) (diagonal : ℂ) (hdiag : 1 ≤ ‖diagonal‖)
    (err : E) (residual : ‖err‖ ≤ Real.sqrt L * δ * E₁)
    (jet : (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
      (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis dim f j) (f j)‖ ≤ Real.sqrt L *
      (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁)) := by
  let u := innerSL ℂ (gramSchmidtOrthonormalBasis dim f j)
  have unit : ‖u‖ = 1 := (innerSL_apply_norm ℂ _).trans
    ((gramSchmidtOrthonormalBasis dim f).orthonormal.norm_eq_one j)
  have contract (x : E) : ‖u x‖ ≤ ‖x‖ := by simpa only [unit, one_mul] using u.le_opNorm x
  have kill : Submodule.span ℂ (f '' Set.Iio j) ≤ LinearMap.ker u.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    exact gramSchmidtOrthonormalBasis_inv_triangular dim f hi
  have jets (s : ι) (hs : s ∈ I) (l : ℕ) (hl : l < t₀) :
      ‖iteratedDeriv l (u ∘ F) (nodes s) / (l.factorial : ℂ)‖ ≤ Real.sqrt L * δ * E₀ := by
    obtain ⟨v, hv, he⟩ := initial s hs l hl
    have zero : u v = 0 := kill hv
    rw [normalized_jet_map u F smooth]
    exact (by simpa only [map_sub, zero, sub_zero] using
      (contract ((l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v)).trans he)
  have hol : Differentiable ℂ (u ∘ F) := u.differentiable.comp (smooth.differentiable (by simp))
  have onDisk := disk_interpolation_bound I nodes rstar R₀ R₁ Lstar S₁ S₂
    (Real.sqrt L * M₁) (Real.sqrt L * δ * E₀) t₀ hN hr hR₀ hR₁ (by positivity)
    inside sep lower sum₁ sum₂ (u ∘ F) hol.diffContOnCl
    (fun z hz ↦ (contract (F z)).trans (outer z hz)) jets
  apply projected_column_from_disk f dim j c diagonal _ err hdiag jet (u ∘ F) (nodes a) t
    R₀ _ M₁ δ _ E₀ E₁ hol.diffContOnCl (by linarith [inside a ha]) _ residual
    (normalized_jet_map u F smooth t (nodes a)).symm
  intro z hz
  exact (onDisk z hz).trans_eq (by ring)

/-- The disk estimate and the product formula on an ordered jet matrix.
The first block spans the initial approximate jets. Each later selected jet
is triangular in the preceding columns up to its stated vector error. -/
theorem determinant_of_disk_jets_at_embedding {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq ι]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I₀ : Finset (Fin L)) (hcap : cap < L) (hrank : I₀.card ≤ cap)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (height₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ)
    (ordered : ∀ j ∉ I₀, ∀ i ∈ I₀, i < j)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j ∈ I₀, ‖f j‖ ≤ Real.sqrt L * Real.exp ρ) →
    (∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' (I₀ : Set (Fin L))),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀) →
    (∀ j ∉ I₀, ∃ a ∈ I, ∃ (t : ℕ) (c : Fin L → ℂ) (u : ℂ) (e : EuclideanSpace ℂ (Fin L)),
      1 ≤ ‖u‖ ∧ ‖e‖ ≤ Real.sqrt L * δ * E₁ ∧
        (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
          (∑ i ∈ Iio j, c i • f i) + u • f j + e) →
    Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤
      Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁) := by
  classical
  intro f q early initial late
  have gpos : 0 ≤ diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ := by unfold diskG0; positivity
  apply extrapolation_at_embedding φ A hA I₀ hrank hcap d Φ₀ Φ ρ _ hd hΦ₀ hρ
    (by positivity) height₀ height₁
  intro j
  by_cases hj : j ∈ I₀
  · rw [ite_eq_left hj]
    apply le_trans (norm_inner_le_norm _ _) _
    rw [OrthonormalBasis.norm_eq_one, one_mul]
    exact early j hj
  · rw [ite_eq_right hj]
    obtain ⟨a, ha, t, c, u, e, hu, he, eqn⟩ := late j hj
    apply projected_column_of_disk_jets f (by simp) j I nodes rstar R₀ R₁ Lstar S₁ S₂
      M₁ δ E₀ E₁ t₀ hN hr hR₀ hR₁ hδ hE₀ inside sep lower sum₁ sum₂ F smooth outer _
      a ha t c u hu e he eqn
    intro s hs l hl
    obtain ⟨v, hv, ev⟩ := initial s hs l hl
    exact ⟨v, Submodule.span_mono (Set.image_mono (fun i hi ↦ ordered j hj i hi)) hv, ev⟩

/-- Disk extrapolation at the representative selected by an infinite place. -/
abbrev determinant_of_disk_jets {K ι : Type*} [Field K] [NumberField K] [DecidableEq ι]
    {L cap : ℕ} (w : InfinitePlace K) :=
  @determinant_of_disk_jets_at_embedding K ι _ _ _ L cap w.embedding

/-- Select the first jet column at each rank increase. Every cutoff has
the same span before and after selection, including cutoffs inside a row
of equal Taylor orders. -/
theorem ordered_jet_pivots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) :
    ∃ P : Finset (Fin N), ∀ b : ℕ,
      let S := {i : Fin N | i ∈ P ∧ i.val < b}
      LinearIndepOn K f S ∧ Submodule.span K (f '' S) =
        Submodule.span K (f '' {i : Fin N | i.val < b}) := by
  classical
  let U (b : ℕ) := {i : Fin N | i.val < b}
  let P := Finset.univ.filter (fun i : Fin N ↦ f i ∉ Submodule.span K (f '' U i.val))
  let S (b : ℕ) := {i : Fin N | i ∈ P ∧ i.val < b}
  refine ⟨P, ?_⟩
  change ∀ b, LinearIndepOn K f (S b) ∧ Submodule.span K (f '' S b) = Submodule.span K (f '' U b)
  intro b
  induction b with
  | zero => simp [S, U]
  | succ b ih =>
    by_cases hb : b < N
    · let i : Fin N := ⟨b, hb⟩
      have eqi (x : Fin N) : x = i ↔ x.val = b := Fin.ext_iff
      have nextU : U (b + 1) = insert i (U b) := by
        ext x
        change x.val < b + 1 ↔ x = i ∨ x.val < b
        rw [eqi]; omega
      by_cases h : i ∈ P
      · have nextS : S (b + 1) = insert i (S b) := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x = i ∨ (x ∈ P ∧ x.val < b)
          by_cases hx : x = i
          · subst x
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨h, Nat.lt_succ_self b⟩⟩
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            simp only [hx, false_or, ltiff]
        have outside : f i ∉ Submodule.span K (f '' S b) := by
          rw [ih.2]
          exact (Finset.mem_filter.mp h).2
        rw [nextU, nextS]
        exact ⟨ih.1.insert outside, by simp only [Set.image_insert_eq, Submodule.span_insert, ih.2]⟩
      · have nextS : S (b + 1) = S b := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x ∈ P ∧ x.val < b
          by_cases hx : x = i
          · subst x; simp [h]
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            rw [ltiff]
        have inside : f i ∈ Submodule.span K (f '' U b) := by
          by_contra out
          exact h (mem_filter.mpr ⟨mem_univ _,out⟩)
        rw [nextS, nextU, Set.image_insert_eq, Submodule.span_insert_eq_span inside]
        exact ih
    · have lo (x : Fin N) : x.val < b := lt_of_lt_of_le x.isLt (Nat.le_of_not_gt hb)
      simpa [S, U, lo, fun x ↦ (lo x).trans (Nat.lt_succ_self b)] using ih

/-- A full-rank jet list admits an ordered basis preserving the column span
at every cutoff. The indices refer to the original list of jets. -/
theorem ordered_jet_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) (full : Submodule.span K (Set.range f) = ⊤) :
    ∃ (e : Fin (Module.finrank K V) ↪o Fin N) (b : Module.Basis (Fin (Module.finrank K V)) K V),
      (∀ j, b j = f (e j)) ∧ ∀ c : ℕ,
        Submodule.span K (f '' {i : Fin N | i ∈ Set.range e ∧ i.val < c}) =
        Submodule.span K (f '' {i : Fin N | i.val < c}) := by
  classical
  obtain ⟨P, prefixes⟩ := ordered_jet_pivots (K := K) f
  have all := prefixes N
  have endSet : {i : Fin N | i ∈ P ∧ i.val < N} = (P : Set (Fin N)) := by
    ext i; simp
  have allSet : {i : Fin N | i.val < N} = Set.univ := Set.eq_univ_of_forall Fin.isLt
  dsimp only at all
  rw [endSet, allSet, Set.image_univ, full] at all
  let b : Module.Basis P K V := Module.Basis.mk all.1 (by
    rw [← Set.image_eq_range f (P : Set (Fin N)), all.2])
  have card := (Module.finrank_eq_card_finset_basis b).symm
  refine ⟨P.orderEmbOfFin card, b.reindex (P.orderIsoOfFin card).symm.toEquiv, ?_, ?_⟩
  · intro j
    simp [b, Finset.coe_orderIsoOfFin_apply]
  · intro c
    rw [P.range_orderEmbOfFin card]
    exact (prefixes c).2

end GammaMeasure
