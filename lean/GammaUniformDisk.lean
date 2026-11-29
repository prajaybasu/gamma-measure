module
public import GammaDiskNodes
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Bounds for the translated lattice disk intersected with its allowed rows. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Finset Real

private theorem row_interval (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by rw [Int.card_Icc]; omega

/-- On a strip of odd height M, each horizontal row has at most W + 1 nodes. -/
theorem strip_disk_upper (hex : Bool) (k W : ℕ) :
    (diskColumns hex (2 * k + 1) W).card ≤ (2 * k + 1) * (W + 1) := by
  let J := (Finset.Icc (0 : ℤ) W) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let f (i : ℤ × ℤ) := ((i.1 + W) / 2, i.2)
  have block (i : ℤ × ℤ) (hi : i ∈ diskColumns hex (2 * k + 1) W) :
      -(W : ℤ) ≤ i.1 ∧ i.1 ≤ W ∧ - (k : ℤ) ≤ i.2 ∧ i.2 ≤ k ∧
        (i.1 + (if hex then i.2 else 0)) % 2 = 1 := by
    rcases mem_filter.mp hi with ⟨h, he, _⟩
    rcases mem_product.mp h with ⟨hx, hy⟩
    rw [mem_Icc] at hx hy
    simpa [show (2 * k + 1) / 2 = k by omega] using
      And.intro hx.1 (And.intro hx.2 (And.intro hy.1 (And.intro hy.2 he)))
  have maps : Set.MapsTo f (diskColumns hex (2 * k + 1) W) J := by
    intro i hi
    obtain ⟨a,b,c,d,_⟩ := block i hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      mem_Icc.mpr ⟨c,d⟩⟩
  have inj : Set.InjOn f (diskColumns hex (2 * k + 1) W) := by
    rintro ⟨s,n⟩ hi ⟨s',n'⟩ hj eq
    obtain rfl : n = n' := congrArg Prod.snd eq
    have e : (s + W) / 2 = (s' + W) / 2 := congrArg Prod.fst eq
    have h := (block _ hi).2.2.2.2
    have h' := (block _ hj).2.2.2.2
    change (s + (if hex then n else 0)) % 2 = 1 at h
    change (s' + (if hex then n else 0)) % 2 = 1 at h'
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  have width : (Finset.Icc (0 : ℤ) W).card = W + 1 := by rw [Int.card_Icc]; omega
  simpa only [J, card_product, width, row_interval, Nat.mul_comm (W + 1)] using count

/-- For W = 2M + 1 the full-disk area overestimates the square strip by at least W²/4. -/
theorem full_disk_deficit (k : ℕ) :
    let M := 2 * k + 1
    let W := 2 * M + 1
    (W : ℝ) ^ 2 / 4 ≤ π * (W / 2 : ℝ) ^ 2 - (diskColumns false M W).card := by
  intro M W
  have hc : ((diskColumns false M W).card : ℝ) ≤ (M : ℝ) * (W + 1 : ℝ) := by
    exact_mod_cast strip_disk_upper false k W
  have hw : (W : ℝ) = 2 * (M : ℝ) + 1 := by dsimp [W]; push_cast; ring
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (W / 2 : ℝ))]

/-- An odd rectangle of L columns and M rows fits as soon as L² + M² ≤ W².
The parity shift is made separately on each of the two lattices. -/
theorem strip_disk_lower (hex : Bool) (k j W : ℕ)
    (fits : (2 * j + 1) ^ 2 + (2 * k + 1) ^ 2 ≤ W ^ 2) :
    (2*k+1) * (2*j+1) ≤ (diskColumns hex (2*k+1) W).card := by
  let J := (Finset.Icc (-(j : ℤ)) j) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let shift (n : ℤ) := (1 - (if hex then n else 0)) % 2
  let f (i : ℤ × ℤ) := (2*i.1 + shift i.2, i.2)
  have fits' : (2*(j:ℤ)+1)^2 + (2*(k:ℤ)+1)^2 ≤ (W:ℤ)^2 := by exact_mod_cast fits
  have maps : Set.MapsTo f J (diskColumns hex (2*k+1) W) := by
    rintro ⟨s,n⟩ hi
    obtain ⟨hs,hn⟩ := mem_product.mp hi
    rw [mem_Icc] at hs hn
    have horizontal : |2*s + shift n| ≤ 2*(j:ℤ)+1 := by
      rw [abs_le]; dsimp [shift]; omega
    have hw : 2*(j:ℤ)+1 ≤ W := by nlinarith [sq_nonneg (2*(k:ℤ)+1)]
    have hsq := sq_le_sq.mpr (horizontal.trans_eq (abs_of_nonneg (by positivity)).symm)
    apply mem_filter.mpr
    constructor
    · apply mem_product.mpr
      exact ⟨mem_Icc.mpr (abs_le.mp (horizontal.trans hw)),
        by simpa [show (2*k+1)/2=k by omega] using mem_Icc.mpr hn⟩
    · constructor
      · dsimp [f,shift]; omega
      · have hrow : |n| ≤ k := abs_le.mpr hn
        have hsquare : n^2 ≤ (k:ℤ)^2 := sq_le_sq.mpr (by simpa using hrow)
        rcases hex with _ | _
        · change 9*(2*s + shift n)^2 + 1*(6*n)^2 ≤ 9*(W:ℤ)^2
          nlinarith
        · change 9*(2*s + shift n)^2 + 3*(3*n+1)^2 ≤ 9*(W:ℤ)^2
          nlinarith [hn.2]
  have inj : Set.InjOn f J := by
    rintro ⟨s,n⟩ _ ⟨s',n'⟩ _ h
    obtain rfl : n = n' := congrArg Prod.snd h
    have a : 2*s + shift n = 2*s' + shift n := congrArg Prod.fst h
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  simpa only [J, card_product, row_interval, Nat.mul_comm (2 * j + 1)] using count

/-- Both disk moments are controlled by support alone, independently of lattice and shift. -/
theorem support_moments {ι : Type*} (I : Finset ι) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (inside : ∀ i ∈ I, ‖z i‖ ≤ r) :
    diskMu1 I z ≤ r ∧ diskMu2 I z ≤ r^2 := by
  by_cases h : I.Nonempty
  · have N : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr h)
    constructor
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ i ∈ I, ‖z i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ I, r := sum_le_sum inside
        _ = _ := by simp [mul_comm]
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ _ ∈ I, r^2 := sum_le_sum fun i hi =>
          pow_le_pow_left₀ (norm_nonneg _) (inside i hi) 2
        _ = _ := by simp [mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, diskMu1, diskMu2, hr]

/-- At outer radius 4R the Blaschke gain is at least three fifths per node.
This version needs neither a node count formula nor numerical disk moments. -/
theorem gain_four_radii {ι : Type*} (I : Finset ι) (z : ι → ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (radius : r ≤ R) (inside : ∀ i ∈ I, ‖z i‖ ≤ r) :
    3 / 5 * (I.card : ℝ) ≤ diskGain I z r R (4*R) := by
  obtain ⟨m1,m2⟩ := support_moments I z hr inside
  have m1' := m1.trans radius
  have m2' := m2.trans (pow_le_pow_left₀ hr radius 2)
  have env : diskV I z R ≤ (2*R)^2 := by
    unfold diskV
    nlinarith [mul_le_mul_of_nonneg_left m1' hR.le]
  have root := Real.sqrt_le_sqrt env
  rw [Real.sqrt_sq (by positivity)] at root
  have rootPos := Real.sqrt_pos.mpr (diskV_pos I z hR)
  have ratio : 2 ≤ 4*R / Real.sqrt (diskV I z R) := (le_div_iff₀ rootPos).2 (by linarith)
  have v : R / (4*R)^2 = 1 / (16*R) := by field_simp; ring
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) ratio
  have c1 : 1 / (16*R) * diskMu1 I z ≤ 1/16 := by
    rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).2; linarith
  have vr : 1 / (16*R) * r ≤ 1/16 := by
    rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).2; linarith
  have c2 : (1 / (16*R))^2 * diskMu2 I z ≤ 1/256 := by
    rw [div_pow, one_pow, one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have tail : (1 / (16*R))^2 * diskMu2 I z / (2*(1 - 1/(16*R)*r)) ≤ 1/480 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  unfold diskGain
  rw [v, mul_comm (3/5 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [Real.log_two_gt_d9]


private theorem reflected_sum_nonpos {α : Type*} (I : Finset α)
    (f : α → ℤ) (r : α → α) (inj : Function.Injective r)
    (flip : ∀ a, f (r a) = -f a) (stay : ∀ a ∈ I, 0 < f a → r a ∈ I) :
    ∑ a ∈ I, f a ≤ 0 := by
  classical
  let P := I.filter (fun a => 0 < f a)
  let N := I.filter (fun a => ¬ 0 < f a)
  have image : P.image r ⊆ N := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨mem,pos⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨stay b mem pos, by rw [flip]; omega⟩
  have cmp := sum_le_sum_of_injOn (f := f) (g := fun i => -f i) r inj.injOn image
    (fun a _ => by simp [flip]) (fun a ha _ => by have := (mem_filter.mp ha).2; omega)
  rw [sum_neg_distrib] at cmp
  have split := I.sum_filter_add_sum_filter_not (fun a => 0 < f a) f
  change (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = _ at split
  omega

private theorem reflect_index (c : ℤ) : Function.Injective
    (fun i : ℤ × ℤ => (i.1,c-i.2)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
  have hx : x=x' := congrArg Prod.fst eqn
  have hy : c-y=c-y' := congrArg Prod.snd eqn
  exact Prod.ext hx (by omega)

/-- The clipped square disk is exactly centred. For the translated hexagonal
disk the mean row index lies between -1 and 0 for every strip and radius. -/
theorem disk_ordinate_bounds (hex : Bool) (M W : ℕ) :
    let I := diskColumns hex M W
    if hex then -(2 * I.card : ℤ) ≤ ∑ i ∈ I, ordinate hex i.2 ∧
      ∑ i ∈ I, ordinate hex i.2 ≤ (I.card : ℤ)
    else ∑ i ∈ I, ordinate hex i.2 = 0 := by
  let I := diskColumns hex M W
  have top : (∑ i ∈ I, i.2) ≤ 0 := by
    apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
    intro i hi pos
    obtain ⟨⟨hx,hl,hu⟩,par,en⟩ :
        _ ∧ _ ∧ _ := by simpa only [I,diskColumns,mem_filter,mem_product,mem_Icc] using hi
    simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub]
    refine ⟨⟨hx,by omega,by omega⟩,?_,?_⟩
    · cases hex <;> simp_all; omega
    · cases hex <;> simp only [diskEnergy, ordinate, Bool.false_eq_true, ↓reduceIte] at en ⊢ <;>
        nlinarith
  cases hex
  · change (∑ i ∈ I, ordinate false i.2) = 0
    have bot : (∑ i ∈ I, -i.2) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
      intro i hi _
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      exact ⟨⟨hx,by omega,by omega⟩,par, by simpa [diskEnergy,ordinate] using en⟩
    rw [sum_neg_distrib] at bot
    have eqn : (∑ i ∈ I, i.2) = 0 := by omega
    simp [ordinate, ← mul_sum, eqn]
  · change -(2 * I.card : ℤ) ≤ _ ∧ _ ≤ (I.card : ℤ)
    have bot : (∑ i ∈ I, (-i.2 - 1)) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index (-2)) (fun _ => by dsimp; omega)
      intro i hi pos
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      refine ⟨⟨hx,by omega,by omega⟩,by simp_all; omega,?_⟩
      simp only [diskEnergy,ordinate,↓reduceIte] at en ⊢
      nlinarith
    simp only [sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,mul_one] at bot
    simp only [ordinate, ↓reduceIte, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    dsimp only [I] at bot top ⊢
    omega

/-- In physical units the hexagonal centroid is within one third of sqrt(3)
periods of the origin, independent of the disk radius. -/
theorem disk_centroid_uniform (hex : Bool) {ω : ℝ} (hp : 0 ≤ ω) (M W : ℕ) :
    diskMu1 (diskColumns hex M W) (columnNode hex ω) ≤
      if hex then ω * sqrt 3 / 3 else 0 := by
  rw [column_first_moment hex hp]
  have h := disk_ordinate_bounds hex M W
  cases hex
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp [h]
  · simp only [↓reduceIte] at h ⊢
    let I := diskColumns true M W
    have ha : |(∑ i ∈ I, ordinate true i.2 : ℤ)| ≤ 2*(I.card : ℤ) := by
      rw [abs_le]
      exact ⟨h.1,by linarith [h.2]⟩
    have hr : |((∑ i ∈ I, ordinate true i.2 : ℤ):ℝ)| ≤ 2*(I.card:ℝ) := by exact_mod_cast ha
    by_cases empty : I.card = 0
    · change _ / (6 * (I.card:ℝ)) ≤ _
      simp only [empty, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have : (0:ℝ) < I.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
      change ω * sqrt 3 * _ / (6 * (I.card:ℝ)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hp (sqrt_nonneg 3))]

end GammaMeasure
