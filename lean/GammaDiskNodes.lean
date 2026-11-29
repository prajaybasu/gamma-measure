module
public import GammaAnalyticRows
public import GammaDiskInterpolation

/-! Vertical-column disk coordinates, in units of one sixth of a real period.
The parity cut selects exactly the translates of the torsion node. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex Finset

def ordinate (hex : Bool) (n : ℤ) : ℤ := if hex then 3*n+1 else 6*n

def diskEnergy (hex : Bool) (s n : ℤ) : ℤ :=
  9*s^2 + (if hex then 3 else 1)*ordinate hex n^2

def nodeScale (hex : Bool) : ℝ := if hex then Real.sqrt 3 else 1

def columnNode (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) : ℂ :=
  ⟨ω*(3*i.1)/6, ω*(nodeScale hex)*(ordinate hex i.2)/6⟩

def diskColumns (hex : Bool) (M W : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(W:ℤ)) W) ×ˢ (Icc (-(↑(M/2):ℤ)) (M/2:ℕ))).filter
    (fun i => (i.1 + (if hex then i.2 else 0)) % 2 = 1 ∧ diskEnergy hex i.1 i.2 ≤ 9*(W:ℤ)^2)

theorem column_node_norm_sq (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) :
    ‖columnNode hex ω i‖^2 = ω^2*(diskEnergy hex i.1 i.2:ℝ)/36 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases hex <;> simp [columnNode, diskEnergy, nodeScale, ordinate] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem column_node_in_disk (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : ‖columnNode hex ω i‖ ≤ ω*W/2 := by
  have bound : (diskEnergy hex i.1 i.2:ℝ) ≤ 9*(W:ℝ)^2 := by
    exact_mod_cast (mem_filter.mp hi).2.2
  have sq := column_node_norm_sq hex ω i
  nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg ω),
    show 0 ≤ ω*(W:ℝ)/2 by positivity]

theorem square_column_translate (m n : ℤ) :
    columnNode false CM.varpi (2*m+1,n) =
      CM.lemniscatic.ω₁/2 + (m*CM.lemniscatic.ω₁+n*CM.lemniscatic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.lemniscatic,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem hex_column_translate (m n : ℤ) :
    columnNode true CM.omegaRho (2*m-n+1,n) =
      CM.hexNode + (m*CM.equianharmonic.ω₁+n*CM.equianharmonic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.hexNode,CM.equianharmonic,CM.rho,CM.r3,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem column_translate_exists (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    ∃ m : ℤ, i.1 = 2*m-(if hex then i.2 else 0)+1 := by
  have parity := (mem_filter.mp hi).2.1
  refine ⟨(i.1+(if hex then i.2 else 0))/2,?_⟩
  omega

/-- Every nonzero difference of two node translates has squared length at
least one in period units, including translates on adjacent hexagonal rows. -/
theorem lattice_step (hex : Bool) (j n : ℤ) (hne : j ≠ 0 ∨ n ≠ 0) :
    1 ≤ j^2 + n^2 - (if hex then j*n else 0) := by
  have pos : 0 < j^2+n^2 := by
    rcases hne with hj|hn
    · nlinarith [sq_pos_of_ne_zero hj,sq_nonneg n]
    · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg j]
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero]; omega
  · change 0 < j^2+n^2-j*n
    nlinarith [sq_nonneg (j-n)]

theorem column_separation (hex : Bool) {M W : ℕ} {i j : ℤ × ℤ} {ω : ℝ}
    (hi : i ∈ diskColumns hex M W) (hj : j ∈ diskColumns hex M W) (hne : i ≠ j) :
    ω ≤ ‖columnNode hex ω i-columnNode hex ω j‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  obtain ⟨n,hn⟩ := column_translate_exists hex hj
  have different : m-n ≠ 0 ∨ i.2-j.2 ≠ 0 := by
    by_contra! eqn
    apply hne
    apply Prod.ext
    · rw [hm,hn,sub_eq_zero.mp eqn.1,sub_eq_zero.mp eqn.2]
    · exact sub_eq_zero.mp eqn.2
  have bound := lattice_step hex (m-n) (i.2-j.2) different
  let normForm := (m-n)^2+(i.2-j.2)^2-(if hex then (m-n)*(i.2-j.2) else 0)
  have eqsq : ‖columnNode hex ω i-columnNode hex ω j‖^2 = ω^2*(normForm:ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    cases hex <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,normForm,columnNode,
      ordinate,nodeScale,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,
      Int.cast_zero,Int.cast_ofNat]
    · ring
    · ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
  have h : (1:ℝ) ≤ normForm := by exact_mod_cast bound
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ω),norm_nonneg (columnNode hex ω
      i-columnNode hex ω j)]

/-- Every row of the rectangular arithmetic matrix occurs on the closed
interpolation disk. On a hexagonal row choose abscissa zero or one according
to its parity; on a square row choose one. -/
theorem disk_has_row (hex : Bool) {M W : ℕ} (odd : M % 2 = 1) (size : 3 ≤ M)
    (width : M ≤ W) (n : ℤ) (lo : -(↑(M / 2) : ℤ) ≤ n) (hi : n ≤ (M / 2 : ℕ)) :
    ∃ s : ℤ, (s,n) ∈ diskColumns hex M W := by
  let k : ℤ := (M/2 : ℕ)
  have splitM : (M:ℤ) = 2*k+1 := by unfold k; omega
  have wk : 2*k+1 ≤ (W:ℤ) := by omega
  have wk2 : (2*k+1)^2 ≤ (W:ℤ)^2 := by
    apply (sq_le_sq₀ (by omega) (by omega)).mpr wk
  have bounds : -k ≤ n ∧ n ≤ k := ⟨lo,hi⟩
  have s : n^2 ≤ k^2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ k-n) (by omega : 0 ≤ k+n)]
  cases hex
  · refine ⟨1,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_false,
      Bool.false_eq_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by norm_num,?_⟩
    nlinarith
  · let u : ℤ := (1-n)%2
    have hu : u = 0 ∨ u = 1 := by dsimp [u]; omega
    refine ⟨u,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by dsimp [u]; omega,?_⟩
    rcases hu with h|h <;> rw [h] <;> nlinarith

theorem matrix_rows (M : ℕ) : Function.Injective (fun r : Fin M => (r.val:ℤ)-(M/2:ℕ)) := by
  intro r s h
  apply Fin.ext
  change (r.val:ℤ) - (M/2:ℕ) = (s.val:ℤ) - (M/2:ℕ) at h
  omega

private theorem column_reflection (hex : Bool) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : (-i.1,i.2) ∈ diskColumns hex M W := by
  simp only [diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
  obtain ⟨⟨⟨lo,up⟩,rows⟩,par,energy⟩ := hi
  refine ⟨⟨⟨by omega,by omega⟩,rows⟩,by omega,?_⟩
  simpa only [diskEnergy,neg_sq] using energy

theorem column_horizontal_sum (hex : Bool) (M W : ℕ) :
    ∑ i ∈ diskColumns hex M W, i.1 = 0 := by
  let I := diskColumns hex M W
  let f (i : ℤ × ℤ) : ℤ × ℤ := (-i.1,i.2)
  have refl (i : ℤ × ℤ) : f (f i) = i := by simp [f]
  have eqn : ∑ i ∈ I, i.1 = ∑ i ∈ I, -i.1 := by
    apply Finset.sum_nbij' f f
    · exact fun _ => column_reflection hex
    · exact fun _ => column_reflection hex
    · exact fun i _ => refl i
    · exact fun i _ => refl i
    · intro i _; simp [f]
  rw [Finset.sum_neg_distrib] at eqn
  change ∑ i ∈ I, i.1 = 0
  omega

theorem column_first_moment (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) (M W : ℕ) :
    let I := diskColumns hex M W
    diskMu1 I (columnNode hex ω) = ω*nodeScale hex*
      |((∑ i ∈ I, ordinate hex i.2 : ℤ):ℝ)|/(6*I.card) := by
  intro I
  have horiz : ∑ i ∈ I, (i.1:ℝ) = 0 := by exact_mod_cast column_horizontal_sum hex M W
  let v := ∑ i ∈ I, ordinate hex i.2
  have z : ∑ i ∈ I, columnNode hex ω i = (ω*nodeScale hex*v/6:ℝ)*Complex.I := by
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [columnNode,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
        Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero]
      rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,horiz]
      ring
    · rw [Complex.im_sum]
      simp only [columnNode,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      simp [v,Finset.sum_div,Finset.mul_sum]
  have hscale : 0 ≤ nodeScale hex := by cases hex <;> simp [nodeScale]
  unfold diskMu1
  rw [z,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_nonneg (mul_nonneg hω hscale),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  ring

/-- The summands are exactly the integer second moments counted by the two
independent disk scans. -/
theorem column_second_moment (hex : Bool) (ω : ℝ) (I : Finset (ℤ × ℤ)) :
    diskMu2 I (columnNode hex ω) =
      ω^2 * ((∑ i ∈ I, diskEnergy hex i.1 i.2 : ℤ):ℝ)/(36*I.card) := by
  unfold diskMu2
  simp_rw [column_node_norm_sq]
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

end GammaMeasure
