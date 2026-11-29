module
public import GammaFullContact

/-! Full rank of the raw arithmetic matrix, including number-field coefficients. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Polynomial PowerSeries Finset
abbrev JetBox (a b : ℕ) := Fin (a+1) × Fin (b+1)

def boxPolynomial {a b : ℕ} (c : JetBox a b → ℂ) : BiPoly :=
  ∑ k, Polynomial.monomial k.2.val (Polynomial.monomial k.1.val (c k / Complex.I^k.2.val))

private theorem box_degree {a b : ℕ} (c : JetBox a b → ℂ) :
    (∀ n, ((boxPolynomial c).coeff n).natDegree ≤ a) ∧ (boxPolynomial c).natDegree ≤ b := by
  constructor
  · intro n
    rw [boxPolynomial,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro k _
    rw [coeff_monomial_apply]
    split
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_monomial_le _).trans (by omega)

private theorem box_inj {a b : ℕ} (c : JetBox a b → ℂ) (hp : boxPolynomial c = 0) : c=0 := by
  funext k
  have h := congrArg (fun q : BiPoly => (q.coeff k.2.val).coeff k.1.val) hp
  simp only [boxPolynomial,finsetSum_coeff,Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single k] at h
  · simpa only [Polynomial.coeff_monomial_same,div_eq_zero_iff,pow_eq_zero_iff',
      Complex.I_ne_zero,false_and,or_false,Pi.zero_apply] using h
  · intro l _ hne
    by_cases h₂ : l.2=k.2
    · have h₁ : l.1≠k.1 := fun he => hne (Prod.ext he h₂)
      simp only [Polynomial.coeff_monomial_apply,Fin.val_inj,h₂,ite_true,h₁,ite_false]
    · simp only [Polynomial.coeff_monomial_apply,Fin.val_inj,h₂,ite_false,Polynomial.coeff_zero]
  · simp

private theorem box_eval {a b : ℕ} (c : JetBox a b → ℂ) (x z : PowerSeries ℂ) :
    (boxPolynomial c).eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*z) =
      ∑ k, PowerSeries.C (c k)*x^k.1.val*z^k.2.val := by
  change eval₂RingHom _ _ _ = _
  rw [boxPolynomial,map_sum]
  apply sum_congr rfl
  intro k _
  change (Polynomial.monomial k.2.val _).eval₂ _ _ = _
  rw [eval₂_monomial]
  change (Polynomial.monomial k.1.val _).eval₂ PowerSeries.C x * _ = _
  rw [eval₂_monomial,mul_pow]
  have hc : PowerSeries.C (c k / Complex.I^k.2.val) * PowerSeries.C Complex.I^k.2.val =
      PowerSeries.C (c k) := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ Complex.I_ne_zero)]
  linear_combination (x^k.1.val*z^k.2.val)*hc

theorem raw_matrix_rank {a b M T : ℕ} {K : Type*} [Field K] (emb : K →+* ℂ)
    (x : PowerSeries ℂ) (Z : Fin M → PowerSeries ℂ)
    (mat : Matrix (Fin M × Fin T) (JetBox a b) K)
    (entries : ∀ j k, emb (mat j k) = PowerSeries.coeff j.2 (x ^ k.1.val * (Z j.1) ^ k.2.val))
    (kernel : ∀ P : BiPoly, (∀ i, (P.coeff i).natDegree ≤ a) → P.natDegree ≤ b →
      (∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*Z
          i)) → P=0) :
    mat.rank = (a+1)*(b+1) := by
  classical
  have ker : LinearMap.ker mat.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    let C' (i : JetBox a b) := emb (c i)
    obtain ⟨hx,hy⟩ := box_degree C'
    have allZero := kernel (boxPolynomial C') hx hy (by
      intro i
      rw [box_eval,PowerSeries.X_pow_dvd_iff]
      intro n hn
      obtain h := congrArg emb (congrFun hc (i,⟨n,hn⟩))
      change emb (∑ j, mat (i,⟨n,hn⟩) j*c j)=emb 0 at h
      simp only [map_sum,map_mul,map_zero,entries] at h
      simp only [map_sum]
      convert h using 1
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,PowerSeries.coeff_C_mul,mul_comm])
    have hz := box_inj C' allZero
    funext i
    exact emb.injective ((congrFun hz i).trans emb.map_zero.symm)
  have h := mat.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  simpa [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,JetBox] using h

theorem square_raw_rank {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β : K) (hβ : β ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      squareRawJet (rows j.1) β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb (squareHorizontal.map (Int.castRingHom ℂ))
    (fun i => squareVertical (rows i) (emb β) (emb α)) _
    (fun j k => square_raw_map emb (rows j.1) β α k.1 k.2 j.2)
    (fun P => square_kernel_trivial rows hr _ _ ((map_ne_zero emb).mpr hβ) hm cutoff P)

theorem hex_raw_rank {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β ε : K)
    (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      hexRawJet (rows j.1) ε β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb PowerSeries.X
    (fun i => hexVertical (rows i) (emb ε) (emb β) (emb α)) _
    (fun j k => hex_raw_map emb (rows j.1) ε β α k.1 k.2 j.2)
    (fun P => hex_kernel_trivial rows hr (emb α) (emb β) (emb ε) (by rw [← map_pow,hε,map_one])
      ((map_ne_zero emb).mpr hβ) hm cutoff P)

end GammaMeasure
