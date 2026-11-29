module
public import GammaChartMatrix
public import GammaNeighborSums

/-! Disk extrapolation for the two actual elliptic interpolation charts.
The remaining analytic inputs concern the size of sigma on two circles.
No hypotheses about a choice of minor or about distances at its nodes enter. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset NumberField LSG.Weierstrass

def entryHeight (hex : Bool) (a b M t : ℕ) (H : ℝ) : ℝ :=
  t*(Real.log 4+1.03883*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
    b*(H+Real.log (3*((M:ℝ)+4)))

def entryNorm (hex : Bool) (a b M t : ℕ) : ℝ :=
  4^t*((if hex then 1 else (5/4:ℝ))^a*(4*((M:ℝ)+4))^b)

def entryError (hex : Bool) (a b M t : ℕ) (B : ℝ) : ℝ :=
  (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*((M:ℝ)+4))^b)

theorem chart_disk_determinant {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (hex sign : Bool) (p : Fin 2 → K) (hne : p 0 ≠ 0)
    {a b M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W) (vb : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (cap : M * t₀ < (a + 1) * (b + 1)) (ord : t₀ ≤ T)
    (H d Φ₀ Φ ρ R₀ R₁ B₀ B₁ Δ E₀ E₁ M₁ : ℝ)
    (height : absAffLogHeight p ≤ H) (degree : (Module.finrank ℚ K : ℝ) ≤ d)
    (posΦ : 0 ≤ Φ₀) (posρ : 0 ≤ ρ) (posE₀ : 0 ≤ E₀) (posE₁ : 0 ≤ E₁) (posM : 0 < M₁)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n)
    (hω : 2 ≤ chartOmega hex) (nNodes : 2≤(diskColumns hex M W).card)
    (inner : chartOmega hex*W/2+1 ≤ R₀) (outer : R₀<R₁)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (p k)‖ ≤ 4) (beta : ‖chartBeta hex‖ ≤ 4) (theta : ‖chartTheta hex‖ ≤ 2)
    (dx : ‖chartBeta hex-φ (p 0)‖≤Δ) (dy : ‖chartTheta hex-φ (p 1)‖≤Δ)
    (pB₀ : 0≤B₀) (pB₁ : 0≤B₁)
    (sigma₀ : ∀ z : ℂ, ‖z‖≤R₀ → ‖sigma (chartPeriods hex) z‖≤B₀)
    (sigma₁ : ∀ z : ℂ, ‖z‖≤R₁+1 → ‖sigma (chartPeriods hex) z‖≤B₁)
    (earlyH : ∀ t<t₀, entryHeight hex a b M t H ≤ Φ₀)
    (lateH : ∀ t<T, entryHeight hex a b M t H ≤ Φ)
    (earlyN : ∀ t<t₀, entryNorm hex a b M t ≤ Real.exp ρ)
    (errors : ∀ t<T, entryError hex a b M t B₀ ≤ if t<t₀ then E₀ else E₁)
    (global : B₁^(2*a+b)*3^a*(1+2*R₁)^b ≤ M₁) :
    let I := diskColumns hex M W
    let ω := chartOmega hex
    let nodes := columnNode hex ω
    let r := ω*W/2
    let n := I.card-1
    let L := (a+1)*(b+1)
    let q := ((M*t₀:ℕ):ℝ)/((L:ℝ)-(M*t₀:ℕ))
    let logs := (n:ℝ)*Real.log ω+certificateNeighborSum .logarithm hex n
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁+
        Δ*(diskG0 I nodes r R₀ R₁ logs (certificateNeighborSum .reciprocal hex n)
             (certificateNeighborSum .reciprocalSquare hex n) t₀*E₀+E₁) := by
  intro I ω nodes r n L q logs
  let A := chartMatrix hex sign a b M T p
  have rank := chart_matrix_rank φ hex sign p hne vb cutoff
  have bound (t : Fin T) (j : Fin M) : absAffLogHeight (A.col (finProdFinEquiv (t,j))) ≤
      entryHeight hex a b M t.val H := by
    apply (chart_matrix_height hex sign _ _ _ _ odd p t j rs).trans
    unfold entryHeight
    gcongr
  have idxEarly (t : Fin T) (j : Fin M) (le : (finProdFinEquiv (t,j)).val < M*t₀) : t.val<t₀ := by
    change j.val+M*t.val < M*t₀ at le
    by_contra! h
    linarith [Nat.mul_le_mul_left M h]
  have inside (s : ℤ × ℤ) (hs : s ∈ I) : ‖nodes s‖≤r :=
    column_node_in_disk (ω := ω) hex (by dsimp [ω]; linarith) hs
  have dpos := (norm_nonneg _).trans dx
  apply disk_determinant_from_raw_matrix φ A rank cap ord d Φ₀ Φ ρ degree posΦ posρ _ _ _
    I nodes r R₀ R₁ logs _ _ M₁ Δ E₀ E₁ nNodes (by dsimp [r,ω]; positivity)
    inner outer dpos posE₀ posE₁ posM inside _ _ _ _
    (analyticVector (chartPeriods hex) (chartTheta hex) a b) (analyticVector_smooth ..) _
    (diskJetIndex M T) (fun s => chartWeight hex a b (nodes s)) _ _ _ _
  · rintro i early
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (earlyH t (idxEarly t j early))
  · rintro i _
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (lateH t t.isLt)
  · rintro i early k
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (chart_matrix_arch φ hex sign _ _ _ _ odd p near t j k).trans (earlyN t (idxEarly t j
        early))
  · intro s hs i hi
    exact hω.trans (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.2
  · intro z hz k; exact (analyticVector_outer _ _ _ _ _ hz.le theta pB₁ sigma₁ k).trans global
  · intro s _ l hl; exact index_before_cut ord s hl
  · exact fun i h => disk_supplies_later_pivots hex odd size width i h
  · intro s hs t _; exact chart_diagonal hex hs t
  · intro s hs t ht k
    apply (chart_matrix_node_error φ hex sign odd p hs ht k B₀ R₀ Δ sgn near beta
      (by linarith) dx dy ((add_le_add_left (inside s hs) 1).trans inner) pB₀ sigma₀).trans
    exact (mul_le_mul_of_nonneg_right (errors t ht) dpos).trans_eq (mul_comm ..)
end GammaMeasure
