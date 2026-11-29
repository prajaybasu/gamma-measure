module
public import GammaTailIntegral

/-! Short-vector and radial-tail comparison for the three neighbor sums. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset Real Set
open scoped Interval

def TailMoment.sign (mode : TailMoment) : ℝ := match mode with
  | .logarithm => 1
  | _ => -1

theorem signed_weight_mono (mode : TailMoment) :
    MonotoneOn (fun x => mode.sign*mode.weight x) (Ici 1) := by
  intro x hx y _ h
  have pos : 0<x := lt_of_lt_of_le zero_lt_one hx
  cases mode
  · simpa [TailMoment.sign,TailMoment.weight] using Real.log_le_log pos h
  · simpa [TailMoment.sign,TailMoment.weight] using neg_le_neg (one_div_le_one_div_of_le pos h)
  · simpa [TailMoment.sign,TailMoment.weight] using
      neg_le_neg (one_div_le_one_div_of_le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le h 2))

theorem ordered_radius_one (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) : 1 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have ne : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have lo : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  apply Real.le_sqrt_of_sq_le
  norm_num
  exact_mod_cast lo

/-- A single signed inequality covers the logarithmic lower bound and both
inverse-power upper bounds. The prefix ends at the smaller of the number
of neighbors and the complete radius-eight enumeration. -/
theorem neighbor_sum_estimate (hex : Bool) (I : Finset (ℤ × ℤ))
    (hI : (0 : ℤ × ℤ) ∉ I) (mode : TailMoment) :
    let S := shortLatticeVectors hex
    let cut := min I.card S.card
    (∑ j : Fin cut, mode.sign*mode.weight
      (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
      mode.sign*(∫ x in (cut:ℝ)..(I.card:ℝ), mode.weight (tailRadius hex x)) ≤
      ∑ j : Fin I.card, mode.sign*mode.weight (orderedRadius hex I j) := by
  intro S cut
  let n := I.card-cut
  have hc : cut ≤ I.card := min_le_left ..
  have hS : cut ≤ S.card := min_le_right ..
  have len : cut+n=I.card := by dsimp [n]; omega
  let F := fun x => mode.sign*mode.weight x
  let g (j : Fin (cut+n)) := F (orderedRadius hex I (j.cast len))
  have splitSum : (∑ j : Fin I.card, F (orderedRadius hex I j)) = ∑ j, g j := by
    apply Fintype.sum_equiv (finCongr len.symm)
    intro j; rfl
  change _ ≤ ∑ j : Fin I.card, F (orderedRadius hex I j)
  rw [splitSum,Fin.sum_univ_add]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    let i : Fin I.card := ⟨j,j.isLt.trans_le hc⟩
    have bounds := ordered_short_prefix hex I hI i
    have small : i.val < (shortLatticeVectors hex).card := j.isLt.trans_le hS
    simp only [small,↓reduceDIte] at bounds
    have nonzero : (0:ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex 0).mp h).1 rfl
    exact signed_weight_mono mode (ordered_radius_one hex S nonzero _) (ordered_radius_one hex I
        hI _) bounds
  · by_cases e : n=0
    · have stop : cut=I.card := by omega
      simp [e,stop]
    · have large : S.card ≤ cut := by dsimp [n,cut] at *; omega
      have z := forward_lattice_tail hex I hI cut n large len.le F
        ((signed_weight_mono mode).mono (Ici_subset_Ici.mpr (by norm_num)))
      rw [show (cut:ℝ)+n = (I.card:ℝ) by exact_mod_cast len] at z
      change (∫ x in (cut:ℝ)..(I.card:ℝ), mode.sign * mode.weight (tailRadius hex x)) ≤ _ at z
      rw [intervalIntegral.integral_const_mul] at z
      apply z.trans_eq
      apply sum_congr rfl
      intro j _
      apply congrArg F
      apply congrArg (orderedRadius hex I)
      apply Fin.ext
      simp [Fin.natAdd]

def nodeDifferences (hex : Bool) (M W : ℕ) (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((diskColumns hex M W).erase s).image (fun i => translateIndex hex i-translateIndex hex s)

theorem node_differences_card (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) :
    (nodeDifferences hex M W s).card = (diskColumns hex M W).card-1 := by
  rw [nodeDifferences,card_image_of_injOn,card_erase_of_mem hs]
  exact (difference_injection hex s).mono (Finset.erase_subset ..)

theorem node_differences_nonzero (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) : (0:ℤ × ℤ) ∉ nodeDifferences hex M W s := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact ne (translateIndex_injective hex mem hs (sub_eq_zero.mp e))

theorem ordered_node_sum (hex : Bool) {M W : ℕ} {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W)
    (ω : ℝ) (hω : 0 < ω) (F : ℝ → ℝ) :
    let I := nodeDifferences hex M W s
    (∑ i ∈ (diskColumns hex M W).erase s, F (‖columnNode hex ω s-columnNode hex ω i‖/ω)) =
      ∑ j : Fin I.card, F (orderedRadius hex I j) := by
  intro I
  let e := lengthOrder hex I
  have sorting : (∑ j : Fin I.card, F (orderedRadius hex I j)) =
      ∑ v : I, F (sqrt (latticeSquare hex v:ℝ)) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [sorting]
  rw [I.sum_coe_sort (fun v : ℤ × ℤ => F (sqrt (latticeSquare hex v:ℝ)))]
  apply Finset.sum_bij (fun i _ => translateIndex hex i-translateIndex hex s)
  · intro i hi; exact mem_image_of_mem _ hi
  · intro i hi j hj eqn
    exact difference_injection hex s (mem_erase.mp hi).2 (mem_erase.mp hj).2 eqn
  · intro j hj
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hj
    exact ⟨a,ha,e⟩
  · intro i hi
    congr 1
    have eqn := difference_norm hex hs (mem_erase.mp hi).2 ω
    rw [norm_sub_rev]
    apply (div_eq_iff hω.ne').mpr
    have nz : 0 ≤ (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
      by_contra! neg
      linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hω) neg,sq_nonneg (‖columnNode hex ω
          i-columnNode hex ω s‖)]
    nlinarith [Real.sq_sqrt nz, mul_nonneg (Real.sqrt_nonneg
      (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ)) hω.le,
      norm_nonneg (columnNode hex ω i-columnNode hex ω s),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).le (sq_nonneg ω),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).ge (sq_nonneg ω)]

/-- Closed expression bounded by the numerical verifier for each of the
three sums, in units of the real period. -/
def certificateNeighborSum (mode : TailMoment) (hex : Bool) (n : ℕ) : ℝ :=
  let S := shortLatticeVectors hex
  let cut := min n S.card
  let A := π/latticeSpacing hex
  let c : ℝ := 9/10
  let mid := min (max (A*(8+c)^2-1) (cut:ℝ)) (n:ℝ)
  let u := inverseRadius A c
  (∑ j : Fin cut, mode.weight (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
    ((mid-cut)*mode.weight 8 + if mid=(n:ℝ) then 0
      else 2*A*(mode.primitive c (u n)-mode.primitive c (u mid)))

theorem disk_neighbor_certificate (mode : TailMoment) (hex : Bool) {M W : ℕ}
    {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 0 < ω) :
    mode.sign*certificateNeighborSum mode hex ((diskColumns hex M W).card-1) ≤
      ∑ i ∈ (diskColumns hex M W).erase s,
        mode.sign*mode.weight (‖columnNode hex ω s-columnNode hex ω i‖/ω) := by
  let I := nodeDifferences hex M W s
  rw [ordered_node_sum hex hs ω hω (fun r => mode.sign*mode.weight r)]
  rw [← node_differences_card hex hs]
  have bound := neighbor_sum_estimate hex I (node_differences_nonzero hex hs) mode
  let cut := min I.card (shortLatticeVectors hex).card
  have le : (cut:ℝ) ≤ (I.card:ℝ) := by exact_mod_cast (min_le_left I.card (shortLatticeVectors
      hex).card)
  dsimp only at bound
  rw [clipped_tail_integral mode hex le,← mul_sum,← mul_add] at bound
  exact bound

/-- Undo normalization by the real period. These are the three geometric
hypotheses of the disk determinant, simultaneously for every center. -/
theorem physical_neighbor_bounds (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 2 ≤ ω) :
    let I := diskColumns hex M W
    let n := I.card-1
    let d := fun i => ‖columnNode hex ω s-columnNode hex ω i‖
    (n:ℝ)*log ω+certificateNeighborSum .logarithm hex n ≤ ∑ i ∈ I.erase s, log (d i) ∧
    (∑ i ∈ I.erase s, (d i)⁻¹) ≤ certificateNeighborSum .reciprocal hex n/2 ∧
    (∑ i ∈ I.erase s, ((d i)⁻¹)^2) ≤ certificateNeighborSum .reciprocalSquare hex n/4 := by
  intro I n d
  have pos : 0<ω := by linarith
  have distpos (i : ℤ × ℤ) (hi : i∈I.erase s) : 0<d i :=
    pos.trans_le (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  have L := disk_neighbor_certificate .logarithm hex hs pos
  have S := disk_neighbor_certificate .reciprocal hex hs pos
  have T := disk_neighbor_certificate .reciprocalSquare hex hs pos
  change _*certificateNeighborSum _ hex n ≤ ∑ i ∈ I.erase s, _*TailMoment.weight _ (d i/ω) at L S T
  simp only [TailMoment.sign, TailMoment.weight, one_mul, neg_one_mul, sum_neg_distrib,
      neg_le_neg_iff] at L S T
  have rewriteL : (∑ i ∈ I.erase s, log (d i/ω)) = (∑ i ∈ I.erase s, log (d i))-(n:ℝ)*log ω := by
    calc
      _ = ∑ i ∈ I.erase s, (log (d i)-log ω) := sum_congr rfl (fun i hi =>
        Real.log_div (distpos i hi).ne' pos.ne')
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hs]
  have R : (∑ i ∈ I.erase s, 1/(d i/ω)) = ω*∑ i ∈ I.erase s, (d i)⁻¹ := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm]
  have R2 : (∑ i ∈ I.erase s, 1/(d i/ω)^2) = ω^2*∑ i ∈ I.erase s, ((d i)⁻¹)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm,mul_pow]
  rw [rewriteL] at L
  rw [R] at S
  rw [R2] at T
  refine ⟨by linarith,?_,?_⟩
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, (d i)⁻¹ :=
      sum_nonneg (fun i hi => inv_nonneg.mpr (distpos i hi).le)
    nlinarith [mul_le_mul_of_nonneg_right hω nonneg]
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, ((d i)⁻¹)^2 := sum_nonneg (fun i _ => sq_nonneg _)
    have scale : 4≤ω^2 := by nlinarith [sq_nonneg (ω-2)]
    nlinarith [mul_le_mul_of_nonneg_right scale nonneg]
end GammaMeasure
