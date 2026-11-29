module
public import GammaRawExtrapolation
public import GammaAnalyticVector

/-! The same rectangular matrix supplies the height, rank and local expansion
on the two disk lattices. The Boolean is true for the hexagonal lattice. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex NumberField Finset PowerSeries LSG.Weierstrass

def chartJet {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (row : ℤ) (p : Fin 2 → K) (i j t : ℕ) : K :=
  if hex then hexRawJet row (if sign then 1 else -1) (p 0) (p 1) i j t
  else squareRawJet row (p 0) (p 1) i j t

def chartMatrix {K : Type*} [Field K] [CharZero K] (hex sign : Bool) (a b M T : ℕ)
    (p : Fin 2 → K) : Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
    chartJet hex sign ((j.1.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.2))

theorem chart_matrix_rank {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M T : ℕ} (p : Fin 2 → K) (hne : p 0 ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (chartMatrix hex sign a b M T p).rank = (a+1)*(b+1) := by
  rw [chartMatrix,jetMatrixByOrder_rank]
  cases hex
  · exact square_raw_rank φ _ (matrix_rows M) _ _ hne hm cutoff
  · apply hex_raw_rank φ _ (matrix_rows M) _ _ _ _ hne hm cutoff
    cases sign <;> norm_num

theorem chart_matrix_apply {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (a b M T : ℕ) (p : Fin 2 → K) (i : Fin ((a + 1) * (b + 1))) (t : Fin T) (r : Fin M) :
    let k := (finProdFinEquiv : JetBox a b ≃ _).symm i
    chartMatrix hex sign a b M T p i (finProdFinEquiv (t,r)) =
      chartJet hex sign ((r.val:ℤ)-(M/2:ℕ)) p k.1 k.2 t := by
  intro k
  let f : Fin T × Fin M → K := fun j => chartJet hex sign ((j.2.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.1
  change f (finProdFinEquiv.symm (finProdFinEquiv (t,r))) = f (t,r)
  rw [Equiv.symm_apply_apply]

theorem centered_row_bound (hex : Bool) {M : ℕ} (odd : M % 2 = 1) (i : Fin M) :
    2*|(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ M := by
  have hin := i.isLt
  have Msplit : (M:ℝ)=2*(↑(M/2):ℝ)+1 := by exact_mod_cast (show M=2*(M/2)+1 by omega)
  have il : 0 ≤ (i.val:ℝ) := by positivity
  have iu : (i.val:ℝ)+1 ≤ M := by exact_mod_cast hin
  suffices u : |(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ (M:ℝ)/2 by linarith
  apply abs_le.mpr
  simp only [Int.cast_sub,Int.cast_natCast]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] <;> constructor <;>
      linarith

theorem affine_height_reindex {K α β : Type*} [Field K] [NumberField K]
    [Finite α] [Finite β] (e : α ≃ β) (x : β → K) :
    absAffLogHeight (x ∘ e) = absAffLogHeight x := by
  have h : affineLift (x ∘ e) = affineLift x ∘ e.optionCongr := by
    funext k; cases k <;> rfl
  unfold absAffLogHeight relAffLogHeight
  rw [h,Height.logHeight_comp_equiv]

theorem chart_matrix_height {K : Type*} [Field K] [NumberField K] (hex sign : Bool)
    (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K) (t : Fin T) (r : Fin M)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight ((chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r))) ≤
      t.val*(Real.log 4+1.03883*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
      b*(absAffLogHeight p + Real.log (3*((M:ℝ)+4))) := by
  let row := (r.val:ℤ)-(M/2:ℕ)
  let raw (k : JetBox a b) := chartJet hex sign row p k.1 k.2 t
  have eqn : (chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r)) =
      raw ∘ finProdFinEquiv.symm := funext (fun _ => chart_matrix_apply ..)
  rw [eqn,affine_height_reindex]
  have u := centered_row_bound hex odd r
  cases hex
  · apply square_column_height row p _ _ a b _ rs
    simpa [row] using u
  · simpa [raw,chartJet] using hex_column_height row sign p _ (by simpa [row] using u) a b t rs

theorem chart_matrix_arch {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K)
    (near : ∀ i, ‖φ (p i)‖ ≤ 4) (t : Fin T) (r : Fin M) (k : Fin ((a + 1) * (b + 1))) :
    ‖φ (chartMatrix hex sign a b M T p k (finProdFinEquiv (t,r)))‖ ≤
      4^t.val * ((if hex then 1 else (5/4:ℝ))^a * (4*((M:ℝ)+4))^b) := by
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  let row := (r.val:ℤ)-(M/2:ℕ)
  have rb := centered_row_bound hex odd r
  rw [chart_matrix_apply]; change ‖φ (chartJet hex sign row p u.1 u.2 t)‖ ≤ _
  have B : 1 ≤ ((M:ℝ)+4)*4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hy := pow_le_pow_right₀ B (Nat.le_of_lt_succ u.2.isLt)
  have hx := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) (Nat.le_of_lt_succ u.1.isLt)
  cases hex
  · simp only [chartJet,Bool.false_eq_true,ite_false,square_raw_map]
    apply (square_raw_arch row _ _ _ 4 (by norm_num) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr
  · simp only [chartJet,ite_true,one_pow,one_mul,hex_raw_map]
    apply (hex_raw_arch row _ _ _ _ 4 (by norm_num) (by cases sign <;> simp) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr

/-- Recover the signed row and Taylor order from the disk certificate's
column index. The remainder in the index definition never wraps on this disk. -/
theorem chart_matrix_disk_entry {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1) (p : Fin 2 → K)
    {i : ℤ × ℤ} (hi : i ∈ diskColumns hex M W) {l : ℕ} (hl : l < T)
    (k : Fin ((a + 1) * (b + 1))) :
    let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
    chartMatrix hex sign a b M T p k (diskJetIndex M T i l) =
      chartJet hex sign i.2 p u.1 u.2 l := by
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).2
  have pos : 0 ≤ i.2+(M/2:ℕ) := by omega
  have lt : (i.2+(M/2:ℕ)).toNat < M := by omega
  rw [diskJetIndex,chart_matrix_apply]
  dsimp only [Fin.ofNat]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt lt,Int.toNat_of_nonneg pos]
  simp

def chartPeriods (hex : Bool) : PeriodPair := if hex then CM.equianharmonic else CM.lemniscatic

def chartOmega (hex : Bool) : ℝ := if hex then CM.omegaRho else CM.varpi

def chartTheta (hex : Bool) : ℂ :=
  if hex then CM.etaRho/(CM.omegaRho:ℂ) else (Real.pi:ℂ)/(CM.varpi:ℂ)^2

def chartBeta (hex : Bool) : ℂ := (Real.pi:ℂ)/(chartOmega hex:ℂ)

def chartWeight (hex : Bool) (a b : ℕ) (z : ℂ) (t l : ℕ) : ℂ :=
  let L := chartPeriods hex
  let V := if hex then analyticJet L.weierstrassP z
           else analyticJet (fun w => -I/4 * L.derivWeierstrassP w) z
  coeff t (analyticJet (sigma L) z ^ (2*a+b) * V^l)

theorem chart_diagonal (hex : Bool) {a b M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (t : ℕ) :
    1 ≤ ‖chartWeight hex a b (columnNode hex (chartOmega hex) s) t t‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate]
    exact square_weight_diagonal m n _ t
  · simp only [ite_true] at hm
    subst j
    simp only [chartOmega,ite_true,hex_column_translate]
    exact hex_weight_diagonal m n _ t

/-- Comparison of the entire functions' normalized derivatives with the
entries of the actual algebraic matrix at every selected disk node. -/
theorem chart_matrix_node_error {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1)
    (p : Fin 2 → K) {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {t : ℕ} (ht : t < T)
    (k : Fin ((a + 1) * (b + 1))) (B R δ : ℝ)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1 : ℂ) else -1) * I)
    (par : ∀ i, ‖φ (p i)‖ ≤ 4) (hβ : ‖chartBeta hex‖ ≤ 4) (hθ : ‖chartTheta hex‖ ≤ 4)
    (dx : ‖chartBeta hex - φ (p 0)‖ ≤ δ) (dy : ‖chartTheta hex - φ (p 1)‖ ≤ δ)
    (node : ‖columnNode hex (chartOmega hex) s‖ + 1 ≤ R) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma (chartPeriods hex) w‖≤B) :
    let z := columnNode hex (chartOmega hex) s
    let F := analyticVector (chartPeriods hex) (chartTheta hex) a b
    ‖(((t.factorial:ℂ)⁻¹ • iteratedDeriv t F z) : EuclideanSpace ℂ _) k -
      ∑ l ∈ range (t+1), chartWeight hex a b z t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))‖ ≤
      (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*(M+4:ℝ))^b)*δ := by
  dsimp only
  rw [analyticVector_jet]
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  have xi := Nat.le_of_lt_succ u.1.isLt
  have yi := Nat.le_of_lt_succ u.2.isLt
  have sumEq :
      (∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))) =
      ∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartJet hex sign s.2 p u.1 u.2 l) := by
    apply sum_congr rfl
    intro l hl
    rw [chart_matrix_disk_entry hex sign odd p hs ((Nat.le_of_lt_succ (mem_range.mp
        hl)).trans_lt ht)]
  rw [sumEq]
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hs).1).2
  let row : Fin M := ⟨(n+(M/2:ℕ)).toNat, by dsimp at limits; omega⟩
  have er : (row.val:ℤ)-(M/2:ℕ)=n := by dsimp [row] at *; omega
  have nr := centered_row_bound hex odd row
  rw [er] at nr
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate,chartJet,
      square_raw_map] at node ⊢
    exact square_node_error m n xi yi t _ _ _ _ _ _ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound
  · simp only [ite_true] at hm
    subst j
    have mapped : φ (if sign then (1:K) else -1) = (if sign then (1:ℂ) else -1) := by
      cases sign <;> simp
    simp only [chartOmega,ite_true,hex_column_translate,chartJet,hex_raw_map,mapped,
      one_pow,one_mul] at node ⊢
    apply hex_node_error m n (if sign then 1 else -1) (sgn rfl)
      (by cases sign <;> norm_num) xi yi t _ _ B R (M:ℝ) δ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound

end GammaMeasure
