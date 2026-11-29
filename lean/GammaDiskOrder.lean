module
public import GammaDiskDifferences
public import Mathlib.Data.Fin.Tuple.Sort

/-! Order statistics for the nonzero lattice differences. Indexing starts
at zero here and the origin counts as one more vector in the area bound. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset Real

def lengthOrder (hex : Bool) (I : Finset (ℤ × ℤ)) : Fin I.card ≃ I :=
  let e : Fin I.card ≃ I := (I.equivFin).symm
  (Tuple.sort (fun j => latticeSquare hex (e j))).trans e

theorem lengthOrder_mono (hex : Bool) (I : Finset (ℤ × ℤ)) :
    Monotone (fun j => latticeSquare hex (lengthOrder hex I j)) := by
  exact Tuple.monotone_sort (fun j : Fin I.card => latticeSquare hex ((I.equivFin.symm j):ℤ × ℤ))

theorem lengthOrder_count (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) (a : ℤ) :
    j.val < (I.filter (fun i => latticeSquare hex i ≤ a)).card ↔
      latticeSquare hex (lengthOrder hex I j) ≤ a := by
  let e := lengthOrder hex I
  have count : (univ.filter (fun k : Fin I.card => latticeSquare hex (e k) ≤ a)).card =
      (I.filter (fun i => latticeSquare hex i ≤ a)).card := by
    apply Finset.card_bij (fun x _ => (e x).val)
    · intro x hx; exact mem_filter.mpr ⟨(e x).property,(mem_filter.mp hx).2⟩
    · intro i _ j _ he; exact e.injective (Subtype.ext he)
    · intro y hy
      obtain ⟨mem,le⟩ := mem_filter.mp hy
      refine ⟨e.symm ⟨y,mem⟩,?_,?_⟩ <;> simp [le]
  rw [←count]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (lengthOrder_mono hex I)

def orderedRadius (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) : ℝ :=
  sqrt (latticeSquare hex (lengthOrder hex I j):ℝ)

theorem ordered_radius_lower (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    sqrt (((j.val:ℝ)+2)/(π/latticeSpacing hex)) - 9/10 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have nz : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have pos : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  have rp : 0 < orderedRadius hex I j := Real.sqrt_pos.mpr (by exact_mod_cast (by omega :
      0<latticeSquare hex v))
  let A := I.filter (fun u => latticeSquare hex u ≤ latticeSquare hex v)
  have idx : j.val < A.card := (lengthOrder_count hex I j _).mpr le_rfl
  have sq := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ latticeSquare hex v) :
      (0:ℝ)≤latticeSquare hex v)
  have count := difference_count_radius hex A rp (fun h => hI (mem_filter.mp h).1) (by
    intro i hi
    change _ ≤ sqrt (latticeSquare hex v:ℝ)^2
    rw [sq]
    exact_mod_cast (mem_filter.mp hi).2)
  have bound : (j.val:ℝ)+2 ≤ π/latticeSpacing hex*(orderedRadius hex I j+9/10)^2 := by
    have d : (j.val:ℝ)+1 ≤ A.card := by exact_mod_cast idx
    linarith
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (div_pos Real.pi_pos (spacing_pos hex))]
  linarith

theorem ordered_short_prefix (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    let S := shortLatticeVectors hex
    if h : j.val < S.card then
      orderedRadius hex S ⟨j.val,h⟩ ≤ orderedRadius hex I j
    else 8 < orderedRadius hex I j := by
  intro S
  let b := latticeSquare hex (lengthOrder hex I j)
  have idx : j.val < (I.filter (fun u => latticeSquare hex u ≤ b)).card :=
    (lengthOrder_count hex I j b).mpr le_rfl
  have cnt (le : b≤64) : j.val < (S.filter (fun u => latticeSquare hex u ≤ b)).card := by
    apply idx.trans_le
    apply Finset.card_le_card
    intro u hu
    obtain ⟨mem,ub⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(short_vector_complete hex u).mpr ⟨fun eq => hI (eq ▸ mem),
      ub.trans le⟩,ub⟩
  split
  · rename_i h
    apply Real.sqrt_le_sqrt
    apply Int.cast_le.mpr
    by_cases le : b≤64
    · exact (lengthOrder_count hex S ⟨j.val,h⟩ b).mp (cnt le)
    · exact ((short_vector_complete hex _).mp (lengthOrder hex S ⟨j.val,h⟩).property).2.trans
        (by omega)
  · rename_i h
    have neg : ¬ b≤64 := fun le => h ((cnt le).trans_le (Finset.card_filter_le ..))
    have high : (64:ℝ)<(b:ℝ) := by exact_mod_cast (by omega : 64<b)
    change 8 < sqrt (b:ℝ)
    exact Real.lt_sqrt_of_sq_lt (by linarith)

def tailRadius (hex : Bool) (x : ℝ) : ℝ :=
  max 8 (sqrt ((x+1)/(π/latticeSpacing hex))-9/10)

theorem tailRadius_monotone (hex : Bool) : Monotone (tailRadius hex) := by
  intro x y h
  unfold tailRadius
  gcongr
  exact div_pos Real.pi_pos (spacing_pos hex) |>.le

theorem ordered_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) (beyond : (shortLatticeVectors hex).card ≤ j.val) :
    tailRadius hex ((j.val:ℝ)+1) ≤ orderedRadius hex I j := by
  have short := ordered_short_prefix hex I hI j
  simp only [Nat.not_lt.mpr beyond,↓reduceDIte] at short
  apply max_le short.le
  simpa only [add_assoc,one_add_one_eq_two] using ordered_radius_lower hex I hI j

/-- Replacing each later order statistic by the integral over the preceding
unit interval is valid for any increasing function on the positive radii.
In particular, log, negative reciprocal and negative reciprocal square all
give lower sums in the direction required by the certificate. -/
theorem forward_lattice_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (cut n : ℕ) (start : (shortLatticeVectors hex).card ≤ cut) (stop : cut + n ≤ I.card)
    (F : ℝ → ℝ) (mono : MonotoneOn F (Set.Ici 8)) :
    (∫ x : ℝ in (cut:ℝ)..((cut:ℝ)+n), F (tailRadius hex x)) ≤
      ∑ i : Fin n, F (orderedRadius hex I ⟨cut+i.val,by omega⟩) := by
  have h : Monotone (fun x => F (tailRadius hex x)) := by
    intro x y le
    exact mono (le_max_left _ _) (le_max_left _ _) (tailRadius_monotone hex le)
  have b := MonotoneOn.integral_le_sum (a := n) (x₀ := (cut:ℝ))
    (h.monotoneOn (s := Set.Icc (cut:ℝ) ((cut:ℝ)+n)))
  apply b.trans
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  let j : Fin I.card := ⟨cut+i.val,by omega⟩
  have order := ordered_tail hex I hI j (by dsimp [j]; omega)
  have arg : (cut:ℝ) + ((i.val+1:ℕ):ℝ) = j.val+1 := by simp [j]; ring
  change F (tailRadius hex _) ≤ F (orderedRadius hex I j)
  rw [arg]
  exact mono (le_max_left _ _) ((le_max_left _ _).trans order) order
end GammaMeasure
