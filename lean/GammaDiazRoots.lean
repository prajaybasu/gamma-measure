module
public import GammaConversionEndpoint
public import GammaDiazVandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-! Root products for the three-root form of the Diaz inequality. -/

@[expose] public noncomputable section
namespace GammaMeasure
open Polynomial Finset Matrix

/-- The ordered pair product is the square of the absolute Vandermonde determinant. -/
private theorem pair_product (n : ℕ) (v : Fin n → ℂ) :
    (∏ i, ∏ j, (if i = j then 1 else ‖v i - v j‖)) = ‖(vandermonde v).det‖^2 := by
  classical
  let f (i j : Fin n) : ℝ := if i < j then ‖v j - v i‖ else 1
  have fac (i j : Fin n) : (if i = j then 1 else ‖v i - v j‖) = f i j * f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f, h, h.ne, h.not_gt, norm_sub_rev]
    · subst j; simp [f]
    · simp [f, h, h.ne', h.not_gt]
  have vdet : (∏ i, ∏ j, f i j) = ‖(vandermonde v).det‖ := by
    rw [det_vandermonde, norm_prod]
    apply prod_congr rfl
    intro i _
    rw [norm_prod]
    change (∏ j : Fin n, if i < j then _ else 1) = _
    rw [← prod_filter]
    congr 1
    ext j
    simp
  simp_rw [fac, prod_mul_distrib]
  rw [prod_comm (f := fun i j ↦ f j i), vdet, pow_two]

private theorem separable_complex {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree) :
    (Q.map (Int.castRingHom ℂ)).Separable := by
  have prim := hi.isPrimitive hd.ne'
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp hi
  simpa only [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _] using (h.separable.map (f := Rat.castHom ℂ))

private theorem enumerate_roots {P : ℂ[X]} (hp : P.Separable) (x : ℂ) :
    ∃ v : Fin P.natDegree → ℂ, Function.Injective v ∧
      Monotone (fun i ↦ ‖x-v i‖) ∧ P.roots = univ.val.map v := by
  classical
  have hn := nodup_roots hp
  have hc : Fintype.card P.roots.toFinset = P.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let π := Tuple.sort (fun i ↦ ‖x-(e i : ℂ)‖)
  let f := π.trans e
  refine ⟨(fun i ↦ (f i : ℂ)), Subtype.val_injective.comp f.injective,
    Tuple.monotone_sort (fun i ↦ ‖x-(e i : ℂ)‖), ?_⟩
  apply (Multiset.Nodup.ext hn (univ.nodup.map (Subtype.val_injective.comp f.injective))).2
  · intro y
    simp only [Multiset.mem_map, mem_val, mem_univ, true_and]
    constructor
    · intro hy
      exact ⟨f.symm ⟨y, by simpa using hy⟩, by simp⟩
    · rintro ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mp (f i).property

private theorem norm_eval_root_derivative {P : ℂ[X]} {n : ℕ} {v : Fin n → ℂ}
    (roots : P.roots = univ.val.map v) (i : Fin n) :
    ‖P.derivative.eval (v i)‖ =
      ‖P.leadingCoeff‖ * ∏ j, (if i = j then 1 else ‖v i-v j‖) := by
  classical
  have hi : v i ∈ P.roots := by simp [roots]
  have deriv : P.derivative.eval (v i) =
      P.leadingCoeff * ((P.roots.erase (v i)).map (fun t ↦ v i - t)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hi]
  rw [deriv, norm_mul, roots]
  congr 1
  rw [← Multiset.map_erase_of_mem _ _ (by simp : i ∈ (univ : Finset (Fin n)).val)]
  simp only [Multiset.map_map]
  change ‖∏ j ∈ univ.erase i, (v i - v j)‖ = _
  rw [norm_prod, ← mul_prod_erase univ (fun j ↦ if i = j then 1 else ‖v i-v j‖) (mem_univ i)]
  simp only [one_mul, ↓reduceIte]
  apply prod_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1.symm]


private theorem det_head {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ‖(vandermonde v).det‖ = (∏ j : Fin n, ‖v j.succ - v 0‖) * ‖(vandermonde (Fin.tail v)).det‖ := by
  simp only [det_vandermonde, norm_prod, Fin.tail_def]
  rw [Fin.prod_univ_succ]
  simp [Fin.Ioi_zero_eq_map, Fin.prod_Ioi_succ]

private theorem vander_lower {Q : ℤ[X]} (hi : Irreducible Q) (hd : 0 < Q.natDegree)
    {n : ℕ} (hn : Q.natDegree = n) (v : Fin n → ℂ)
    (roots : (Q.map (Int.castRingHom ℂ)).roots = univ.val.map v) :
    1 ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖ ^ n * ‖(vandermonde v).det‖ := by
  classical
  let P := Q.map (Int.castRingHom ℂ)
  let A := ‖P.leadingCoeff‖
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = n := (natDegree_map_eq_of_injective hinj Q).trans hn
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective hinj _
  have age : 1 ≤ A := by
    rw [show A = _ from congrArg norm lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  let R := resultant Q Q.derivative Q.natDegree (Q.natDegree-1)
  have castR : (R : ℂ) = resultant P P.derivative P.natDegree (P.natDegree-1) := by
    dsimp only [R, P]
    rw [derivative_map, resultant_map_map, natDegree_map_eq_of_injective hinj]
    rfl
  have sep := separable_complex hi hd
  have nz : R ≠ 0 := by
    intro h
    have := resultant_ne_zero P P.derivative sep
    apply this
    rw [natDegree_derivative, ← castR, h, Int.cast_zero]
  have low : 1 ≤ ‖(R : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs nz
  have eqR : ‖(R : ℂ)‖ = (A^(n-1)*A^n) * ‖(vandermonde v).det‖^2 := by
    rw [castR, resultant_eq_prod_eval _ _ _ (by simp [natDegree_derivative]) (IsAlgClosed.splits P),
      deg, roots, Multiset.map_map, norm_mul, norm_pow]
    change _ * ‖∏ j, P.derivative.eval (v j)‖ = _
    rw [norm_prod]
    change A^(n-1) * (∏ j, ‖P.derivative.eval (v j)‖) = _
    simp_rw [norm_eval_root_derivative (P := P) roots]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pair_product, mul_assoc]
  change 1 ≤ ‖(Q.leadingCoeff : ℂ)‖ ^ n * ‖(vandermonde v).det‖
  rw [← lc]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [one_pow, mul_pow, sq (‖P.leadingCoeff‖ ^ n)]
  exact (low.trans_eq eqR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ age (Nat.sub_le n 1)) (by positivity))
    (sq_nonneg _))


private theorem three_roots_bound {n : ℕ} (x : ℂ) (v : Fin (n + 3) → ℂ)
    (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (lower : 1 ≤ A ^ (n + 3) * ‖(vandermonde v).det‖) :
    ‖x-v 0‖^6 ≤ (A * ∏ i, ‖x-v i‖)^3 * (2:ℝ)^(3*(n+3)) *
      ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * (A * ∏ i, max 1 ‖v i‖)^(n+3) := by
  classical
  let z₁ := v 0
  let z₂ := Fin.tail v 0
  let z₃ := Fin.tail (Fin.tail v) 0
  let u := Fin.tail (Fin.tail (Fin.tail v))
  let H := ∏ j, max 1 ‖u j‖
  let X := ∏ i, ‖x-v i‖
  let M := ∏ i, max 1 ‖v i‖
  have small := diaz_three_distances x z₁ z₂ z₃ u
    (mon (Fin.zero_le _))
    (mon (show (0 : Fin (n+2)).succ ≤ (0 : Fin (n+1)).succ.succ by change (1:ℕ) ≤ 2; decide))
    (fun j ↦ mon (show (0 : Fin (n+1)).succ.succ ≤ j.succ.succ.succ by
      change 2 ≤ j.val + 3; omega))
  let U := ‖z₂-z₁‖ * ‖z₃-z₁‖ * ‖z₃-z₂‖ *
    ∏ j, (‖u j-z₁‖ * ‖u j-z₂‖ * ‖u j-z₃‖)
  have hx : ‖x-z₁‖^6 * U ≤ 2^(3*n+3) * X^3 := by
    convert small using 2
    dsimp only [X, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    simp [Fin.tail_def, mul_assoc]
  have dv : ‖(vandermonde v).det‖ = U * ‖(vandermonde u).det‖ := by
    rw [det_head v, det_head (Fin.tail v), det_head (Fin.tail (Fin.tail v))]
    dsimp only [U, z₁, z₂, z₃, u]
    rw [Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n),
      Fin.prod_univ_succ (n := n)]
    simp only [Fin.tail_def, prod_mul_distrib]
    ring
  have htail : ‖(vandermonde u).det‖ ≤ (Real.sqrt n)^n * H^(n-1) := by
    simpa only [H, prod_pow] using diaz_vandermonde_tail u
  have hH : 1 ≤ H := one_le_prod₀ fun j _ ↦ le_max_left _ _
  have hM : H ≤ M := by
    dsimp only [M]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n+1), Fin.prod_univ_succ (n := n)]
    change H ≤ max 1 _ * (max 1 _ * (max 1 _ * H))
    exact (le_mul_of_one_le_left (by linarith) (le_max_left ..)).trans
      ((le_mul_of_one_le_left (by positivity) (le_max_left ..)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left ..)))
  have qH : H^(n-1) ≤ M^(n+3) :=
    (pow_le_pow_left₀ (by linarith) hM _).trans (pow_le_pow_right₀ (hH.trans hM) (by omega))
  have q2 : (2:ℝ)^(3*n+3) ≤ 2^(3*(n+3)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have qn : (Real.sqrt n)^n ≤ ((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) := by
    have h1 : 1 ≤ Real.sqrt ((n+3:ℕ):ℝ) := by rw [Real.one_le_sqrt]; push_cast; linarith
    calc
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^n := by gcongr; exact_mod_cast (by omega : n ≤ n+3)
      _ ≤ (Real.sqrt ((n+3:ℕ):ℝ))^(n+3) := pow_le_pow_right₀ h1 (by omega)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; congr 1; ring
  have x0 : 0 ≤ X := prod_nonneg fun _ _ ↦ norm_nonneg _
  have xa : X^3 ≤ (A*X)^3 :=
    pow_le_pow_left₀ x0 (le_mul_of_one_le_left x0 ha) _
  change ‖x-z₁‖^6 ≤ _ * _ * _ * (A*M)^(n+3)
  calc
    _ ≤ ‖x-z₁‖^6 * (A^(n+3)*‖(vandermonde v).det‖) :=
      le_mul_of_one_le_right (by positivity) lower
    _ = (‖x-z₁‖^6 * U) * ‖(vandermonde u).det‖ * A^(n+3) := by rw [dv]; ring
    _ ≤ (2^(3*n+3) * X^3) * ((Real.sqrt n)^n * H^(n-1)) * A^(n+3) := by
      gcongr
    _ ≤ (2^(3*(n+3)) * (A*X)^3) * (((n+3:ℕ):ℝ)^(((n+3:ℕ):ℝ)/2) * M^(n+3)) * A^(n+3) := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The three-root argument also covers degrees one and two by a direct product bound. -/
private theorem selected_root {n : ℕ} (x : ℂ) (v : Fin n → ℂ)
    (hn : 0 < n) (mon : Monotone fun i ↦ ‖x - v i‖) (A : ℝ) (ha : 1 ≤ A)
    (he : A * (∏ i, ‖x - v i‖) ≤ 1) (lower : 1 ≤ A ^ n * ‖(vandermonde v).det‖) :
    ∃ i, ‖x-v i‖^6 ≤ (A * ∏ j, ‖x-v j‖)^3 * (2:ℝ)^(3*n) *
      (n:ℝ)^((n:ℝ)/2) * (A * ∏ j, max 1 ‖v j‖)^n := by
  by_cases big : 3 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' big
    exact ⟨0, three_roots_bound x v mon A ha lower⟩
  let i : Fin n := ⟨0,hn⟩
  let t := ‖x-v i‖
  let E := A * ∏ j, ‖x-v j‖
  have hE : t^n ≤ E := by
    calc
      t^n = ∏ _j : Fin n, t := by simp
      _ ≤ ∏ j, ‖x-v j‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ mon (show i ≤ j from Nat.zero_le _))
      _ ≤ E := le_mul_of_one_le_left (prod_nonneg fun _ _ ↦ norm_nonneg _) ha
  have ht : t ≤ 1 := le_of_pow_le_pow_left₀ hn.ne' zero_le_one (by simpa using hE.trans he)
  have tn : 0 ≤ t := norm_nonneg _
  have h₆ : t^6 ≤ E^3 := by
    calc
      _ ≤ t^(n*3) := pow_le_pow_of_le_one tn ht (by omega)
      _ = (t^n)^3 := pow_mul _ _ _
      _ ≤ E^3 := pow_le_pow_left₀ (pow_nonneg tn _) hE _
  have nd : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cp : 1 ≤ (n:ℝ)^((n:ℝ)/2) := Real.one_le_rpow nd (by positivity)
  have mp : 1 ≤ A * ∏ j, max 1 ‖v j‖ := one_le_mul_of_one_le_of_one_le ha
    (one_le_prod₀ fun _ _ ↦ le_max_left ..)
  refine ⟨i,h₆.trans ?_⟩
  change E^3 ≤ E^3 * _ * _ * _
  calc
    E^3 ≤ E^3 * (2:ℝ)^(3*n) :=
      le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ (by norm_num))
    _ ≤ _ := (le_mul_of_one_le_right (by dsimp [E]; positivity) cp).trans
      (le_mul_of_one_le_right (by dsimp [E]; positivity) (one_le_pow₀ mp))

/-- Diaz's nearest-root inequality for every real argument, specialized to three roots. -/
theorem diazAt_all (x : ℝ) : DiazAt x := by
  classical
  intro Q hi hd he
  let P := Q.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have deg : P.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj _
  have lc : P.leadingCoeff = (Q.leadingCoeff : ℂ) := leadingCoeff_map_of_injective hinj _
  obtain ⟨v, _, mon, roots⟩ := enumerate_roots (separable_complex hi hd) (x:ℂ)
  have ev : ‖P.eval (x:ℂ)‖ = |Q.eval₂ (Int.castRingHom ℝ) x| := by
    have coe : P.eval (x:ℂ) = (Q.eval₂ (Int.castRingHom ℝ) x : ℝ) := by
      change (Q.map (Int.castRingHom ℂ)).eval (x:ℂ) = Complex.ofRealHom _
      rw [eval_map, hom_eval₂, show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ
          from Subsingleton.elim _ _, Complex.ofRealHom_eq_coe]
    rw [coe, Complex.norm_real, Real.norm_eq_abs]
  have value : ‖P.eval (x:ℂ)‖ = ‖P.leadingCoeff‖ * ∏ i, ‖(x:ℂ)-v i‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, roots, Multiset.map_map, norm_mul]
    exact congrArg (_ * ·) (norm_prod _ _)
  have measure : P.mahlerMeasure = ‖P.leadingCoeff‖ * ∏ i, max 1 ‖v i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, roots, Multiset.map_map]
    rfl
  have ha : 1 ≤ ‖P.leadingCoeff‖ := by
    rw [lc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hi.ne_zero)
  have low := vander_lower hi hd deg.symm v roots
  rw [← lc] at low
  obtain ⟨i,bound⟩ := selected_root (x:ℂ) v (deg ▸ hd) mon _ ha
    (by rwa [← value, ev]) low
  refine ⟨v i, ?_, ?_⟩
  · have hr : v i ∈ P.roots := by rw [roots]; simp
    simpa only [P, IsRoot, eval_map] using (isRoot_of_mem_roots hr)
  · have pos := (zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero hi.ne_zero))
    rw [← value, ev, ← measure, deg] at bound
    rw [mul_comm (Real.log _) _, Real.exp_natCast_mul, Real.exp_log pos]
    exact bound

end GammaMeasure
