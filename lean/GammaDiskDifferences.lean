module
public import GammaDiskNodes
public import GammaLatticePacking

/-! Differences of disk nodes in the integer coordinates used to enumerate
the short lattice vectors of squared norm at most 64. -/

@[expose] public noncomputable section
namespace GammaMeasure
open Finset

def latticeSquare (hex : Bool) (v : ℤ × ℤ) : ℤ :=
  v.1^2 + v.2^2 - (if hex then v.1*v.2 else 0)

def translateIndex (hex : Bool) (i : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1+(if hex then i.2 else 0))/2,i.2)

theorem translateIndex_recovers (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    i.1 = 2*(translateIndex hex i).1 - (if hex then i.2 else 0)+1 := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  simp only [translateIndex]
  omega

theorem translateIndex_injective (hex : Bool) {M W : ℕ} :
    Set.InjOn (translateIndex hex) (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro i hi j hj e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change i.2 = j.2 at ey
  have a := translateIndex_recovers hex hi
  have b := translateIndex_recovers hex hj
  exact Prod.ext (by rw [a,b,ex,ey]) ey

theorem difference_injection (hex : Bool) {M W : ℕ} (s : ℤ × ℤ) :
    Set.InjOn (fun i => translateIndex hex i-translateIndex hex s)
      (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro _ hi _ hj h
  exact translateIndex_injective hex hi hj (sub_left_inj.mp h)

theorem difference_norm (hex : Bool) {M W : ℕ} {s i : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (hi : i ∈ diskColumns hex M W) (ω : ℝ) :
    ‖columnNode hex ω i-columnNode hex ω s‖^2 =
      ω^2*(latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
  have ei := translateIndex_recovers hex hi
  have es := translateIndex_recovers hex hs
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero] at ei es <;>
    simp only [latticeSquare,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_pow,columnNode,ordinate,nodeScale,ite_true,Bool.false_eq_true,ite_false,
      Int.cast_one,Int.cast_ofNat,sub_zero]
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2)
    ring
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2 - (_ - _)*((i.2:ℝ)-s.2))
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring

def shortLatticeVectors (hex : Bool) : Finset (ℤ × ℤ) :=
  ((Icc (-16) 16) ×ˢ (Icc (-16) 16)).filter (fun v =>
    1 ≤ latticeSquare hex v ∧ latticeSquare hex v ≤ 64)

theorem short_vector_complete (hex : Bool) (v : ℤ × ℤ) :
    v ∈ shortLatticeVectors hex ↔ v ≠ 0 ∧ latticeSquare hex v ≤ 64 := by
  have lower (ne : v ≠ 0) : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  have twice : v.1^2+v.2^2 ≤ 2*latticeSquare hex v := by
    cases hex <;> simp [latticeSquare] <;> nlinarith [sq_nonneg (v.1-v.2),sq_nonneg
        v.1,sq_nonneg v.2]
  simp only [shortLatticeVectors,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun e => by subst v; cases hex <;> norm_num [latticeSquare] at h, h.2⟩
  · rintro ⟨ne,le⟩
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,lower ne,le⟩ <;>
      nlinarith [sq_nonneg v.1,sq_nonneg v.2,sq_nonneg (v.1-8),sq_nonneg (v.1+8),
        sq_nonneg (v.2-8),sq_nonneg (v.2+8)]

def latticeSpacing (hex : Bool) : ℝ := if hex then Real.sqrt 3/2 else 1

theorem spacing_pos (hex : Bool) : 0 < latticeSpacing hex := by cases hex <;> simp [latticeSpacing]

/-- All nonzero difference vectors of length at most R, even when only a
subset of the lattice is represented. The unit subtracted in the release
verifier is the origin, inserted before the area estimate. -/
theorem difference_count_radius (hex : Bool) (I : Finset (ℤ × ℤ)) {R : ℝ}
    (hr : 0 < R) (nonzero : (0 : ℤ × ℤ) ∉ I)
    (radius : ∀ i ∈ I, (latticeSquare hex i : ℝ) ≤ R ^ 2) :
    (I.card:ℝ)+1 ≤ Real.pi/latticeSpacing hex*(R+9/10)^2 := by
  let offset := fun j : ℤ => if hex then (j:ℝ)/2 else 0
  have small : latticeSpacing hex ≤ 1 := by
    cases hex
    · norm_num [latticeSpacing]
    · simp only [latticeSpacing,ite_true]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have count := lattice_disk_count (insert 0 I) offset hr (spacing_pos hex) small (by
    intro i hi
    have bound : (latticeSquare hex i:ℝ) ≤ R^2 := by
      rcases mem_insert.mp hi with h|h
      · subst i; cases hex <;> simpa [latticeSquare] using sq_nonneg R
      · exact radius i h
    apply le_trans _ bound
    cases hex
    · simp [latticeSquare,latticeSpacing,offset]
    · simp [latticeSquare,latticeSpacing,offset]
      nlinarith only [show Real.sqrt 3 ^2 * (i.2:ℝ)^2 = 3*(i.2:ℝ)^2 by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]])
  simpa [nonzero] using count
end GammaMeasure
