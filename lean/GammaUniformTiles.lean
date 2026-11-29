module
public import GammaUniformDisk
public import GammaChartScalars

/-! Interior and exterior approximations to a translated lattice disk with a row cutoff. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Complex Finset Real

def rowOffset (hex : Bool) : ℝ := if hex then latticeSpacing hex / 3 else 0

private theorem off_bounds (hex : Bool) :
    0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
  have := spacing_pos hex
  cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

theorem tile_components (hex : Bool) (s n : ℤ) :
    (columnNode hex 1 (s,n)).re = s/2 ∧
    (columnNode hex 1 (s,n)).im = latticeSpacing hex*n + rowOffset hex := by
  constructor <;> cases hex <;> simp [columnNode,nodeScale,ordinate,latticeSpacing,rowOffset] <;>
    ring

def inTile (hex : Bool) (i : ℤ × ℤ) (z : ℂ) : Prop :=
  |z.re - (columnNode hex 1 i).re| ≤ 1/2 ∧
    |z.im - (columnNode hex 1 i).im| ≤ latticeSpacing hex/2

def padding (hex : Bool) : ℝ := Real.sqrt (1 + latticeSpacing hex^2)/2

private theorem tile_distance {hex : Bool} {i : ℤ × ℤ} {z : ℂ} (h : inTile hex i z) :
    ‖z-columnNode hex 1 i‖ ≤ padding hex := by
  have v := spacing_pos hex
  obtain ⟨hx,hy⟩ := h
  have x2 := sq_le_sq.mpr (hx.trans_eq (abs_of_pos (by norm_num)).symm)
  have y2 := sq_le_sq.mpr (hy.trans_eq (abs_of_pos (by positivity)).symm)
  have eqn := Complex.sq_norm (z-columnNode hex 1 i)
  rw [Complex.normSq_apply] at eqn
  simp only [sub_re, sub_im] at eqn
  dsimp [padding]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2),
    sqrt_nonneg (1 + latticeSpacing hex^2)]

/-- A clipped disk shrunk by a tile half-diagonal lies inside the retained tiles.
The strip has half-height kv independently of the lattice translate. -/
theorem inside_tiles (hex : Bool) (k W : ℕ) {z : ℂ}
    (disk : ‖z‖ ≤ (W : ℝ) / 2 - padding hex)
    (strip : |z.im| ≤ (k : ℝ) * latticeSpacing hex) :
    ∃ i ∈ diskColumns hex (2 * k + 1) W, inTile hex i z := by
  let v := latticeSpacing hex
  let off := rowOffset hex
  let n := round ((z.im-off)/v)
  let parity : ℤ := (1 - (if hex then n else 0)) % 2
  let j := round (z.re - (parity:ℝ)/2)
  let s := 2*j + parity
  have vp : 0 < v := spacing_pos hex
  have ⟨op,ou⟩ : 0 ≤ off ∧ off ≤ v/3 := off_bounds _
  have yn : |z.im-(v*n+off)| ≤ v/2 := by
    have rr := abs_sub_round ((z.im-off)/v)
    have ident : z.im-(v*n+off) = (((z.im-off)/v)-n)*v := by field_simp; ring
    rw [ident,abs_mul,abs_of_pos vp]
    linarith [mul_le_mul_of_nonneg_right rr vp.le]
  have xn : |z.re - (s:ℝ)/2| ≤ 1/2 := by
    have rr := abs_sub_round (z.re - (parity:ℝ)/2)
    convert rr using 2
    dsimp [s]; push_cast; ring
  have tile : inTile hex (s,n) z := by
    simpa only [inTile, (tile_components hex s n).1,(tile_components hex s n).2] using
      And.intro xn yn
  have node : ‖columnNode hex 1 (s,n)‖ ≤ (W:ℝ)/2 := by
    have tr := norm_sub_le z (z-columnNode hex 1 (s,n))
    rw [sub_sub_cancel] at tr
    linarith [tile_distance tile]
  have horizontal : -(W:ℤ) ≤ s ∧ s ≤ W := by
    have side := (Complex.abs_re_le_norm (columnNode hex 1 (s,n))).trans node
    rw [(tile_components hex s n).1, abs_le] at side
    constructor
    · exact_mod_cast (by linarith : -(W:ℝ) ≤ (s:ℝ))
    · exact_mod_cast (by linarith : (s:ℝ) ≤ W)
  have vertical : -(k:ℤ) ≤ n ∧ n ≤ k := by
    obtain ⟨yl,yu⟩ := abs_le.mp yn
    obtain ⟨sl,su⟩ := abs_le.mp strip
    have lo : -(k:ℝ)-1 < n := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have hi : (n:ℝ) < (k:ℝ)+1 := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have l : -(k:ℤ)-1 < n := by exact_mod_cast lo
    have u : n < (k:ℤ)+1 := by exact_mod_cast hi
    omega
  refine ⟨(s,n),?_,tile⟩
  simp only [diskColumns,mem_filter,mem_product,mem_Icc,show (2*k+1)/2 = k by omega]
  refine ⟨⟨horizontal,vertical⟩,?_,?_⟩
  · dsimp [s,parity]; omega
  · have en := column_node_norm_sq hex 1 (s,n)
    simp only [one_pow,one_mul] at en
    have upper := pow_le_pow_left₀ (norm_nonneg _) node 2
    exact_mod_cast (by nlinarith : (diskEnergy hex s n:ℝ) ≤ 9*(W:ℝ)^2)

/-- Each retained tile stays inside the enlarged disk and the enlarged row strip. -/
theorem tiles_inside (hex : Bool) (k W : ℕ) {i : ℤ × ℤ}
    (mem : i ∈ diskColumns hex (2 * k + 1) W) {z : ℂ} (tile : inTile hex i z) :
    ‖z‖ ≤ (W:ℝ)/2 + padding hex ∧
      |z.im| ≤ (k : ℝ) * latticeSpacing hex + latticeSpacing hex/2 + rowOffset hex := by
  constructor
  · have node := column_node_in_disk hex zero_le_one mem
    have tr := norm_add_le (z-columnNode hex 1 i) (columnNode hex 1 i)
    rw [sub_add_cancel] at tr
    linarith [tile_distance tile]
  · obtain ⟨_,rows⟩ := mem_product.mp (mem_filter.mp mem).1
    have yr := mem_Icc.mp rows
    rw [show (2*k+1)/2=k by omega] at yr
    have rn : |(i.2:ℝ)| ≤ k := by exact_mod_cast (abs_le.mpr yr : |i.2| ≤ (k:ℤ))
    have v := spacing_pos hex
    have o := (off_bounds hex).1
    have tr := abs_add_le (z.im - (columnNode hex 1 i).im) ((columnNode hex 1 i).im)
    rw [sub_add_cancel] at tr
    have c := (tile_components hex i.1 i.2).2
    have loc := tile.2
    have b := abs_add_le (latticeSpacing hex*i.2) (rowOffset hex)
    rw [abs_mul, abs_of_pos v, abs_of_nonneg o] at b
    rw [c] at tr loc
    linarith [mul_le_mul_of_nonneg_left rn v.le]

end GammaMeasure.UniformLaw
