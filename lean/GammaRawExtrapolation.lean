module
public import GammaPivotJets
public import GammaRowMargins
public import GammaDiskNodes

/-! Disk extrapolation from the rectangular arithmetic matrix. The choice of
a square minor and the cancellation of all lower Taylor orders are internal. -/
@[expose] public noncomputable section
open scoped ContDiff
namespace GammaMeasure
open Finset NumberField

/-- The row is numbered from zero after shifting the vertical strip to start
at zero. Remainders only extend the index map outside its Taylor range. -/
def diskJetIndex (M T : ℕ) [NeZero M] [NeZero T] (i : ℤ × ℤ) (l : ℕ) : Fin (T*M) :=
  finProdFinEquiv (Fin.ofNat T l, Fin.ofNat M (i.2+(M/2:ℕ)).toNat)

theorem index_before_cut {M T t₀ : ℕ} [NeZero M] [NeZero T] (ord : t₀ ≤ T)
    (s : ℤ × ℤ) {l : ℕ} (hl : l < t₀) : (diskJetIndex M T s l).val < M*t₀ := by
  change (Fin.ofNat M _).val + M*(l%T) < M*t₀
  rw [Nat.mod_eq_of_lt (hl.trans_le ord)]
  have h := Nat.mul_le_mul_left M (show l+1 ≤ t₀ from hl)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem disk_supplies_later_pivots (hex : Bool) {M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W)
    (i : Fin (T * M)) (afterCut : M * t₀ ≤ i.val) :
    ∃ s ∈ diskColumns hex M W, ∃ t < T, t₀ ≤ t ∧ diskJetIndex M T s t = i ∧
      ∀ l < t, diskJetIndex M T s l < i := by
  obtain ⟨⟨t,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  let n : ℤ := (r.val:ℤ)-(M/2:ℕ)
  have hi : n ≤ (M/2:ℕ) := by dsimp [n]; omega
  have lo : -(↑(M/2):ℤ) ≤ n := by dsimp [n]; omega
  obtain ⟨s,hs⟩ := disk_has_row hex odd size width n lo hi
  have rr : Fin.ofNat M (n+(M/2:ℕ)).toNat = r := by
    apply Fin.ext
    dsimp only [n]
    simp [Fin.ofNat,Nat.mod_eq_of_lt r.isLt]
  have eqn : diskJetIndex M T (s,n) t.val = finProdFinEquiv (t,r) := by
    unfold diskJetIndex
    rw [rr]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
  refine ⟨(s,n),hs,t.val,t.isLt,?_,eqn,?_⟩
  · by_contra! lt
    have h := Nat.mul_le_mul_left M (show t.val+1 ≤ t₀ from lt)
    rw [Nat.mul_add,Nat.mul_one] at h
    change M*t₀ ≤ r.val + M*t.val at afterCut
    omega
  · intro l hl
    unfold diskJetIndex
    rw [rr]
    apply lower_order_before
    exact (Nat.mod_eq_of_lt (hl.trans t.isLt)).trans_lt hl

theorem disk_determinant_from_raw_matrix {K ι : Type*} [Field K] [NumberField K] [DecidableEq ι]
    {L N cap T t₀ : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K)
    (full : A.rank = L) (hcap : cap < L) (orders : t₀ ≤ T)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ i : Fin N, i.val < cap → absAffLogHeight (A.col i) ≤ Φ₀)
    (height₁ : ∀ i : Fin N, cap ≤ i.val → absAffLogHeight (A.col i) ≤ Φ)
    (earlyNorm : ∀ (i : Fin N), i.val < cap → ∀ k, ‖φ (A k i)‖ ≤ Real.exp ρ)
    (I : Finset ι) (nodes : ι → ℂ) (r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ r) (inner : r+1 ≤ R₀) (radii : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ r)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s-nodes a‖)
    (logs : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s-nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s-nodes a‖⁻¹ ≤ S₁/2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s-nodes a‖⁻¹)^2 ≤ S₂/4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ∀ k, ‖F z k‖ ≤ M₁)
    (idx : ι → ℕ → Fin N) (weight : ι → ℕ → ℕ → ℂ)
    (earlyIdx : ∀ s ∈ I, ∀ l < t₀, (idx s l).val < cap)
    (laterIdx : ∀ i : Fin N, cap ≤ i.val → ∃ s ∈ I, ∃ t < T, t₀ ≤ t ∧
      idx s t = i ∧ ∀ l < t, idx s l < i)
    (diag : ∀ s ∈ I, ∀ t < T, 1 ≤ ‖weight s t t‖)
    (entries : ∀ s ∈ I, ∀ t < T, ∀ k,
      ‖(((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s)) : EuclideanSpace ℂ (Fin L)) k -
        ∑ l ∈ range (t+1), weight s t l * φ (A k (idx s l))‖ ≤ δ*(if t < t₀ then E₀ else E₁)) :
    let q := (cap:ℝ)/((L:ℝ)-cap)
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁ +
        δ*(diskG0 I nodes r R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁) := by
  classical
  obtain ⟨e,nonzero,prefixes⟩ := ordered_embedded_minor φ A full
  let cut := univ.filter (fun j => (e j).val < cap)
  let P := A.submatrix id e
  have low (j : Fin L) : j ∈ cut ↔ (e j).val < cap := by simp [cut]
  have later (j : Fin L) (hj : j ∉ cut) : cap ≤ (e j).val := Nat.le_of_not_gt (mt (low j).mpr hj)
  have emb (j : Fin L) : embeddedJet φ (A.col (e j)) = WithLp.toLp 2 (fun i => φ (P i j)) := rfl
  have vjet (s : ι) (hs : s ∈ I) (t : ℕ) (ht : t < T) :=
    embedded_jet_error φ A (idx s) (weight s t) t
      ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s))
      (mul_nonneg hδ (show 0 ≤ if t < t₀ then E₀ else E₁ by
        split <;> assumption)) (entries s hs t ht)
  have ordered : ∀ j ∉ cut, ∀ i ∈ cut, i < j := by
    intro j hj i hi
    exact e.lt_iff_lt.mp ((low i).mp hi |>.trans_le (later j hj) : (e i).val < (e j).val)
  apply determinant_of_disk_jets_at_embedding φ P nonzero cut hcap (pivot_initial_card e cap)
    d Φ₀ Φ ρ hd hΦ₀ hρ (fun j hj => height₀ (e j) ((low j).mp hj))
    (fun j hj => height₁ (e j) (later j hj)) ordered I nodes r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁
    t₀ hN hr inner radii hδ hE₀ hE₁ hM inside sep logs sum₁ sum₂ F smooth
    (fun z hz => by simpa using euclidean_norm_of_component_bounds (F z) hM.le (outer z hz))
  · intro j hj
    simpa only [emb,Fintype.card_fin] using euclidean_norm_of_component_bounds (embeddedJet φ
        (A.col (e j))) (Real.exp_pos _).le
      (earlyNorm (e j) ((low j).mp hj))
  · intro s hs l hl
    have est := vjet s hs l (hl.trans_le orders)
    rw [ite_eq_left hl,← mul_assoc] at est
    have rep := initial_jet_representation (fun i => embeddedJet φ (A.col i)) e cap l (idx s)
      (weight s l) (prefixes cap) (fun i hi => earlyIdx s hs i (hi.trans_lt hl)) _ est
    simpa [cut,emb] using rep
  · intro j hj
    obtain ⟨s,hs,t,ht,h₀,eqn,lt⟩ := laterIdx (e j) (later j hj)
    have est := vjet s hs t ht
    rw [ite_eq_right (Nat.not_lt.mpr h₀),← mul_assoc] at est
    obtain ⟨c,v,hv,rep⟩ := late_jet_representation φ A e prefixes j t (idx s) (weight s t) _
      eqn lt est
    exact ⟨s,hs,t,c,weight s t t,v,diag s hs t ht,hv,rep⟩

end GammaMeasure
