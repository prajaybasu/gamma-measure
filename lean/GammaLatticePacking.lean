module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SumIntegralComparisons

/-! Radial lattice counting by horizontal chords of a Euclidean disk. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset Real Set
open scoped Interval

theorem quarter_circle_integral :
    (∫ x : ℝ in 0..1, sqrt (1-x^2)) = π/4 := by
  let f := fun x : ℝ => sqrt (1-x^2)
  have h : Continuous f := by unfold f; fun_prop
  have reflection : (∫ x : ℝ in -1..0, f x) = ∫ x : ℝ in 0..1, f x := by
    have sub := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 0) f
    simpa [f] using sub
  have sum := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0) (h.intervalIntegrable 0 1)
  rw [reflection] at sum
  change _ + _ = ∫ x : ℝ in -1..1, sqrt (1-x^2) at sum
  rw [integral_sqrt_one_sub_sq] at sum
  change (∫ x : ℝ in 0..1, f x) = π/4
  linarith

/-- The total half-width of the positive rows is bounded by the area of
one quarter of a disk divided by the row spacing. -/
theorem lattice_chord_sum {R v : ℝ} (hr : 0 < R) (hv : 0 < v) {n : ℕ} (hn : v * n ≤ R) :
    ∑ k ∈ range n, sqrt (R^2-(v*(k+1:ℝ))^2) ≤ π*R^2/(4*v) := by
  let c := v/R
  let f := fun x : ℝ => sqrt (1-x^2)
  have hc : 0<c := div_pos hv hr
  have h : Continuous f := by unfold f; fun_prop
  have hcn : c*n≤1 := by dsimp [c]; rw [div_mul_eq_mul_div,div_le_one hr]; exact hn
  have anti : AntitoneOn (fun x : ℝ => f (c*x)) (Icc 0 (0+n)) := by
    intro x hx y _ hxy
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg hc.le hx.1) (mul_le_mul_of_nonneg_left
        hxy hc.le) 2) 1
  have sum := anti.sum_le_integral
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at sum
  have comp := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (n:ℝ)) (f := f) c
  rw [mul_zero] at comp
  have mono : (∫ x in (0:ℝ)..c*n, f x) ≤ ∫ x in (0:ℝ)..1, f x := by
    apply intervalIntegral.integral_mono_interval le_rfl (by positivity) hcn
    · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
    · exact h.intervalIntegrable 0 1
  have expr (q : ℝ) : sqrt (R^2-(v*q)^2) = R*f (c*q) := by
    rw [show R^2-(v*q)^2 = R^2*(1-(c*q)^2) by dsimp [c]; field_simp]
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr.le]
  simp_rw [expr,← mul_sum]
  have hi : c*(∑ k ∈ range n, f (c*((k:ℝ)+1))) ≤ π/4 := by
    calc _ ≤ c*(∫ x in (0:ℝ)..n, f (c*x)) := mul_le_mul_of_nonneg_left sum hc.le
         _ = _ := comp
         _ ≤ _ := mono
         _ = _ := quarter_circle_integral
  apply (le_div_iff₀ (by positivity : 0<4*v)).mpr
  have cv : c*R=v := div_mul_cancel₀ _ hr.ne'
  nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (2*R)),
    congrArg (fun x : ℝ => (4*R)*(∑ k ∈ range n, f (c*((k:ℝ)+1)))*x) cv]


/-- A horizontal interval of length twice the half-width contains at most
one plus its length in integer points, for any real shift of the row. -/
theorem shifted_row_card (I : Finset ℤ) (x w : ℝ) (hw : 0 ≤ w)
    (positions : ∀ j ∈ I, |(j : ℝ) - x| ≤ w) : (I.card:ℝ) ≤ 2*w+1 := by
  by_cases h : I.Nonempty
  · let a := I.min' h
    let b := I.max' h
    have sub : I ⊆ Finset.Icc a b := fun i hi =>
      Finset.mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have ab : a≤b := le_max' _ _ (min'_mem _ h)
    have count : (I.card:ℤ) ≤ b+1-a := by
      rw [← Int.card_Icc_of_le a b (by omega)]
      exact_mod_cast Finset.card_le_card sub
    have count' : (I.card:ℝ) ≤ (b:ℝ)+1-a := by exact_mod_cast count
    have lo := (abs_le.mp (positions a (min'_mem _ h))).1
    have hi := (abs_le.mp (positions b (max'_mem _ h))).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; linarith

/-- Any finite subset of a row-shifted lattice in a disk obeys the area
bound used for the tail in the certificate. The square and triangular
lattices have row spacing 1 and √3/2 respectively. -/
theorem lattice_disk_count (I : Finset (ℤ × ℤ)) (offset : ℤ → ℝ)
    {R v : ℝ} (hr : 0 < R) (hv : 0 < v) (hv' : v ≤ 1)
    (inside : ∀ i ∈ I, ((i.1 : ℝ) - offset i.2) ^ 2 + (v * i.2) ^ 2 ≤ R ^ 2) :
    (I.card:ℝ) ≤ π/v*(R+9/10)^2 := by
  let n := ⌊R/v⌋₊
  have dn : v*n≤R := by
    have bound := Nat.floor_le (div_nonneg hr.le hv.le)
    exact (by simpa [mul_comm,n] using (le_div_iff₀ hv).mp bound)
  let w := fun j : ℤ => sqrt (R^2-(v*j)^2)
  let f := fun j : ℤ => 2*w j+1
  have symm : f.Even := by intro j; simp [f,w]
  have Maps : (I:Set (ℤ × ℤ)).MapsTo Prod.snd (Finset.Icc (-(n:ℤ)) n) := by
    intro i hi
    have hit := inside i hi
    have half : v*(i.2.natAbs:ℝ) ≤ R := by
      rw [Nat.cast_natAbs,Int.cast_abs,← abs_of_pos hv,← abs_mul]
      exact (sq_le_sq.mp (by nlinarith [sq_nonneg ((i.1:ℝ)-offset i.2)] :
          (v*(i.2:ℝ))^2 ≤ R^2)).trans_eq (abs_of_pos hr)
    have bound : i.2.natAbs≤n := Nat.le_floor ((le_div_iff₀ hv).mpr (by linarith))
    apply Finset.mem_Icc.mpr
    omega
  have row (j : ℤ) : ((I.filter (fun i => i.2=j)).card:ℝ) ≤ f j := by
    let S := I.filter (fun i => i.2=j)
    have inject : Set.InjOn Prod.fst (S:Set (ℤ × ℤ)) := by
      intro i hi k hk h
      exact Prod.ext h ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    rw [← card_image_of_injOn inject]
    apply shifted_row_card _ (offset j) (w j) (Real.sqrt_nonneg _)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    apply Real.abs_le_sqrt
    linarith [inside i hit]
  have all : (I.card:ℝ) ≤ ∑ j ∈ Finset.Icc (-(n:ℤ)) n, f j := by
    exact (by simpa only [← Nat.cast_sum, ← card_eq_sum_card_fiberwise Maps] using
      sum_le_sum (fun j (_ : j ∈ Finset.Icc (-(n:ℤ)) n) => row j))
  rw [sum_Icc_of_even_eq_range symm, sum_range_succ'] at all
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.sqrt_sq hr.le, smul_add, Nat.cast_ofNat, f,
      w] at all
  have chords := lattice_chord_sum hr hv dn
  have upper : v*(I.card:ℝ) ≤ π*R^2 + (2*v+2)*R+v := by
    nlinarith [mul_le_mul_of_nonneg_left all hv.le,(le_div_iff₀ (by positivity : 0<4*v)).mp chords]
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  have linear : (2*v+2)*R ≤ ((18/10:ℝ)*π)*R := by
    gcongr; linarith [Real.pi_gt_three]
  nlinarith [Real.pi_gt_three]
end GammaMeasure
