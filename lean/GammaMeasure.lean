module
public import Mathlib

@[expose] public section
namespace GammaMeasure
open Finset

theorem consecutive_nonneg (j : ℤ) : 0 ≤ j * (j + 1) := by
  rcases le_or_gt 0 j with hj | hj
  · exact mul_nonneg hj (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem square_shift (j n : ℤ) : 0 ≤ j^2 + j + n^2 := by
  nlinarith [consecutive_nonneg j, sq_nonneg n]

theorem hex_shift (j n : ℤ) : 0 ≤ j^2 - j*n + n^2 + j := by
  nlinarith [consecutive_nonneg j, consecutive_nonneg (j-n), consecutive_nonneg n]

/-- Multiplicities are retained when the componentwise contact budgets are summed. -/
theorem factor_budget {ι : Type*} (I : Finset ι) (e x y : ι → ℕ) (ν M a₀ a b : ℕ)
    (hx : a₀ + ∑ i ∈ I, e i * x i ≤ a) (hy : ∑ i ∈ I, e i * y i ≤ b) :
    ν*M*a₀ + ∑ i ∈ I, e i*(4*x i*y i + 2*y i + min M (y i)) ≤ a*max (ν*M) (4*b) + 3*b := by
  let C := max (ν*M) (4*b)
  have hi (i : ι) (h : i ∈ I) :
      e i*(4*x i*y i + 2*y i + min M (y i)) ≤ C*(e i*x i) + 3*(e i*y i) := by
    by_cases he : e i = 0
    · simp [he]
    have hyi : e i*y i ≤ b := (single_le_sum (f := fun l ↦ e l*y l)
      (fun _ _ ↦ Nat.zero_le _) h).trans hy
    have hy' : y i ≤ b := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)).trans hyi
    have hm : 4*y i ≤ C := (Nat.mul_le_mul_left 4 hy').trans (le_max_right _ _)
    calc
      _ ≤ e i*(4*x i*y i + 2*y i + y i) := by gcongr; exact min_le_right _ _
      _ = (4*y i)*(e i*x i) + 3*(e i*y i) := by ring
      _ ≤ _ := by gcongr
  have hsum := sum_le_sum hi
  simp only [sum_add_distrib, ← mul_sum] at hsum
  calc
    _ ≤ C*a₀ + (C*(∑ i ∈ I, e i*x i) + 3*(∑ i ∈ I, e i*y i)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) hsum
    _ = C*(a₀ + ∑ i ∈ I, e i*x i) + 3*(∑ i ∈ I, e i*y i) := by ring
    _ ≤ C*a + 3*b := by gcongr
    _ = _ := by rw [Nat.mul_comm C a]

def Accepts (D K U c m : ℕ) : Prop := 208*D*m > 625*(U*D + c*K*m + 1)
deriving Decidable

theorem quarter_conversion :
    let D := 51798194527
    let K := 3269750364
    let U := K+(10*K+20+999999)/1000000
    let m := 40719172165
    Accepts D K U 4 m ∧ ¬ Accepts D K U 4 (m-1) ∧
      U*D+4*K*m+1 = 701934971139715373915 := by decide

theorem third_conversion :
    let D := 30285331547
    let K := 2547390562
    let U := K+(10*K+20+999999)/1000000
    let m := 31660276516
    Accepts D K U 3 m ∧ ¬ Accepts D K U 3 (m-1) ∧
      U*D+3*K*m+1 = 319102607999910413669 := by decide

/-- A zero index denotes a constant row term, contributing denominator one.
Sorting all indices avoids separate prime-power counts. -/
theorem integration_denominator {b t : ℕ} (n : Fin b → ℕ) (h : ∑ i, n i ≤ t) :
    (∏ i, max 1 (n i)) ∣ ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  let σ := Tuple.sortDesc n
  have hs : ∑ i, n (σ i) ≤ t := by rwa [Equiv.sum_comp σ n]
  rw [← Equiv.prod_comp σ (fun i ↦ max 1 (n i))]
  apply prod_dvd_prod_of_dvd
  intro i _
  have hsum : (i.val+1)*n (σ i) ≤ t := calc
    _ = ∑ _j ∈ Iic i, n (σ i) := by simp [Fin.card_Iic]
    _ ≤ ∑ j ∈ Iic i, n (σ j) :=
      sum_le_sum (fun j hj ↦ Tuple.antitone_sortDesc n (mem_Iic.mp hj))
    _ ≤ ∑ j, n (σ j) := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ ≤ t := hs
  by_cases hn : n (σ i) = 0
  · simp [hn]
  have hpos : 1 ≤ n (σ i) := Nat.pos_of_ne_zero hn
  rw [max_eq_right hpos]
  apply dvd_lcm (f := id) (b := n (σ i))
  exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rwa [Nat.mul_comm])⟩

theorem blaschke_log_lower (w : ℂ) (hw : ‖w‖ < 1) :
    -w.re - ‖w‖^2 / (2*(1-‖w‖)) ≤ Real.log ‖1-w‖ := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -w) (by simpa)
  let z := Complex.log (1 + -w) - -w
  have hr := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  dsimp [z] at hr
  simp only [Complex.log_re, ← sub_eq_add_neg] at hr
  rw [norm_neg, ← sub_eq_add_neg] at h
  have he : ‖w‖^2 * (1-‖w‖)⁻¹ / 2 = ‖w‖^2 / (2*(1-‖w‖)) := by
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [he] at h
  linarith

/-- AM–GM on the squared node distances, including zero distances. -/
theorem disk_product {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (z : ℂ)
    (nodes : ι → ℂ) (V : ℝ)
    (h : ∑ i ∈ I, ‖z - nodes i‖ ^ 2 ≤ I.card * V) :
    ∏ i ∈ I, ‖z-nodes i‖ ≤ V^((I.card : ℝ)/2) := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hg := Real.geom_mean_le_arith_mean I (fun _ ↦ (1 : ℝ))
    (fun i ↦ ‖z-nodes i‖^2) (by simp) (by simpa) (fun _ _ ↦ sq_nonneg _)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hg
  have hg' := hg.trans ((div_le_iff₀ hc).mpr (show ∑ i ∈ I, ‖z - nodes i‖^2 ≤ V * I.card by
    linarith))
  rw [prod_pow] at hg'
  have hp : 0 ≤ ∏ i ∈ I, ‖z-nodes i‖ := prod_nonneg (fun _ _ ↦ norm_nonneg _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hg' (by positivity : 0 ≤
      (I.card:ℝ)/2)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hp, ← Real.rpow_mul hp,
    show (↑(2:ℕ):ℝ)*(I.card:ℝ)⁻¹*((I.card:ℝ)/2) = 1 by push_cast; field_simp,
    Real.rpow_one] at hh

/-- Last comparison of the upper and lower determinant bounds, retaining the
rank of the initial block until division by the positive codimension. -/
theorem determinant_comparison (L r d Φ₀ Φ ρ C Δ B q : ℝ)
    (hL : r < L) (hd : 0 ≤ d) (hΦ₀ : 0 ≤ Φ₀)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hB : 0 < B) (hq : r ≤ q * (L - r))
    (lower : -d * (r * Φ₀ + (L - r) * Φ) - d / 2 * L * C ≤ Δ)
    (upper : Δ ≤ L / 2 * C + r * ρ + (L - r) * Real.log B) :
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*C)) ≤ B := by
  rw [← Real.exp_log hB]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hL)
  nlinarith [lower.trans upper, mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ d*Φ₀ + ρ + (d+1)/2*C by positivity)]

open scoped ComplexConjugate in
theorem disk_second_moment {ι : Type*} (I : Finset ι) (nodes : ι → ℂ) (z : ℂ) :
    ∑ i ∈ I, ‖z-nodes i‖^2 ≤ I.card * ‖z‖^2 + (∑ i ∈ I, ‖nodes i‖^2) +
      2*‖z‖*‖∑ i ∈ I, nodes i‖ := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum,
    ← mul_sum, ← map_sum]
  have h := (neg_le_abs (z * conj (∑ i ∈ I, nodes i)).re).trans
    (Complex.abs_re_le_norm _)
  rw [norm_mul, Complex.norm_conj] at h
  linarith

/-- Weighted sum at s = 3. D controls the total degree including multiplicity,
and t controls total log Mahler measure. C budgets the weighted sum of the
root-separation costs. -/
theorem summed_diaz {ι : Type*} (I : Finset ι) (e d τ w B : ι → ℝ)
    (D t β C : ℝ) (hD : 1 ≤ D)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 1 ≤ d i ∧ d i ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i)
    (deg : ∑ i ∈ I, e i * d i ≤ D) (mass : ∑ i ∈ I, e i * τ i ≤ t)
    (cost : ∑ i ∈ I, e i * B i ≤ C) (weight : β * D * t ≤ ∑ i ∈ I, e i * w i)
    (root : ∀ i ∈ I, w i ≤ d i * τ i / 3 + 2 * B i + d i * Real.log 2 + d i * Real.log (d i) / 6) :
    β*D*t ≤ D*t/3 + 2*C + D*(Real.log 2 + Real.log D/6) := by
  let l := Real.log 2 + Real.log D/6
  have hl : 0 ≤ l := by dsimp [l]; positivity [Real.log_nonneg hD]
  have hi (i : ι) (h : i ∈ I) :
      e i*w i ≤ (D/3)*(e i*τ i) + 2*(e i*B i) + l*(e i*d i) := by
    have hlog := Real.log_le_log (by linarith [(hd i h).1]) (hd i h).2
    have ht := mul_le_mul_of_nonneg_right (hd i h).2 (hτ i h)
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d i by linarith [(hd i h).1])
    apply (mul_le_mul_of_nonneg_left (root i h) (he i h)).trans
    dsimp [l]
    nlinarith [mul_nonneg (he i h) (sub_nonneg.mpr ht),
      mul_nonneg (he i h) (sub_nonneg.mpr hs)]
  have total := weight.trans (sum_le_sum hi)
  simp only [sum_add_distrib, ← mul_sum] at total
  calc
    _ ≤ _ := total
    _ ≤ (D/3)*t + 2*C + l*D := by gcongr
    _ = _ := by dsimp [l]; ring

theorem conversion_contradiction {D m h β U c K η ℓ : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hh : 0 < h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - ℓ / (m * h)) :
    ¬ β*D*(m*h) ≤ D*(m*h)/3 + 2*((U*D+c*K*m)*h) + D*ℓ := by
  have hmh := mul_pos hm hh
  have hbudget : ℓ/(m*h) < β-1/3-2*η := by linarith
  have hlog := (div_lt_iff₀ hmh).mp hbudget
  nlinarith [mul_lt_mul_of_pos_left hlog hD, mul_lt_mul_of_pos_right accept hh]

/-- The translated Vandermonde remains invertible over an arbitrary jet ring,
including rings with nilpotents. -/
theorem jet_vandermonde {K R : Type*} [Field K] [CommRing R] (φ : K →+* R)
    {n : ℕ} (c : Fin n → K) (hc : Function.Injective c) (y : R) (u : Fin n → R)
    (h : ∀ i, ∑ j : Fin n, (φ (c i) + y) ^ j.val * u j = 0) : u = 0 := by
  let V := Matrix.vandermonde fun i ↦ φ (c i) + y
  have hd : IsUnit V.det := by
    dsimp [V]; rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde]
    simpa [Matrix.det_vandermonde] using
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)).map φ
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
  simpa only [Matrix.mulVec_zero] using (funext h : V.mulVec u = 0)

open PowerSeries in
theorem horizontal_contact {K : Type*} [Field K] (x : K⟦X⟧) (u : K) (ν : ℕ)
    (hx : constantCoeff x = u) (hν : (x - C u).order = ν)
    (p : Polynomial K) (hp : p ≠ 0) :
    (p.eval₂ C x).order = (p.rootMultiplicity u * ν : ℕ) := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp u
  have hq' : q.eval u ≠ 0 := fun h ↦ hq (Polynomial.dvd_iff_isRoot.mpr h)
  have hconst : constantCoeff (q.eval₂ C x) = q.eval u := by
    clear he hq hq'
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [ha,hb]
    | monomial n a => simp [Polynomial.eval₂_monomial, hx]
  have hu : IsUnit (q.eval₂ C x) := isUnit_iff_constantCoeff.mpr (hconst ▸
      isUnit_iff_ne_zero.mpr hq')
  conv_lhs => rw [he]
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    order_mul, order_pow, order_zero_of_isUnit hu, hν, nsmul_eq_mul]

open PowerSeries in
/-- With more distinct rows than the vertical degree, a nonzero horizontal
coefficient survives reduction modulo the T-th power of the local parameter.
The b+1 rows are selected from the original M by their indices. -/
theorem many_rows_full_rank {K : Type*} [Field K] (x y : K⟦X⟧) (u : K) (ν a b M T : ℕ)
    (hx : constantCoeff x = u) (hν : (x - C u).order = ν)
    (hm : b < M) (ht : ν * a < T) (c : Fin M → K) (hc : Function.Injective c)
    (p : Fin (b + 1) → Polynomial K) (hp : ∀ j, (p j).natDegree ≤ a)
    (jets : ∀ i, X ^ T ∣ ∑ j : Fin (b + 1), (C (c i) + y) ^ j.val * (p j).eval₂ C x) :
    p = 0 := by
  classical
  let I : Ideal K⟦X⟧ := Ideal.span {X^T}
  let ψ := Ideal.Quotient.mk I
  let pick := Fin.castLEEmb hm
  let c' := c ∘ pick
  have hzero := jet_vandermonde (ψ.comp C) c' (hc.comp pick.injective) (ψ y)
    (fun j ↦ ψ ((p j).eval₂ C x)) (by
      intro i
      have hmem : ψ (∑ j : Fin (b+1), (C (c (pick i))+y)^j.val * (p j).eval₂ C x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (jets (pick i)))
      simpa [map_sum, map_mul, map_add, map_pow, c'] using hmem)
  funext j
  by_contra h
  change p j ≠ 0 at h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hzero j)
  have hdvd : X^T ∣ (p j).eval₂ C x := Ideal.mem_span_singleton.mp hmem
  have horder := nat_le_order_iff.mpr (X_pow_dvd_iff.mp hdvd)
  rw [horizontal_contact x u ν hx hν (p j) h] at horder
  have hmult : (p j).rootMultiplicity u ≤ (p j).natDegree := by
    simpa using Polynomial.natDegree_le_of_dvd ((p j).pow_rootMultiplicity_dvd u) h
  have hT : T ≤ (p j).rootMultiplicity u * ν := by exact_mod_cast horder
  exact (not_le.mpr ht) (hT.trans (by rw [Nat.mul_comm]; gcongr; exact hmult.trans (hp j)))

/-- Common denominator of a product after allowing a row constant of
denominator three in each slot. -/
theorem column_denominator {b t : ℕ} (n d : Fin b → ℕ) (hn : ∑ i, n i ≤ t)
    (hd : ∀ i, d i ∣ 3 * max 1 (n i)) :
    (∏ i, d i) ∣ 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  apply (prod_dvd_prod_of_dvd d (fun i ↦ 3*max 1 (n i)) (fun i _ ↦ hd i)).trans
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  exact Nat.mul_dvd_mul_left _ (integration_denominator n hn)

/-- Summation of the finite-height separation costs before the Diaz bound. -/
theorem separation_cost {ι : Type*} (I : Finset ι) (e d τ : ι → ℝ)
    (D m K U c h : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (degree : ∑ i ∈ I, e i * d i ≤ D) (height : ∑ i ∈ I, e i * τ i ≤ m * h)
    (number : ∑ i ∈ I, e i ≤ D) (margin : 10 * K + Real.log 100 ≤ (U - K) * h)
    (hD : 0 ≤ D) :
    ∑ i ∈ I, e i*(K*d i*(h+10)+c*K*τ i+Real.log 100) ≤ (U*D+c*K*m)*h := by
  calc
    _ = (K*(h+10))*(∑ i ∈ I, e i*d i) + (c*K)*(∑ i ∈ I, e i*τ i) +
        Real.log 100*(∑ i ∈ I, e i) := by
      simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
    _ ≤ (K*(h+10))*D + c*K*(m*h) + Real.log 100*D := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right margin hD]

/-- A rational approximation close to the target has logarithmic height at
most log(5q). Consequently the loss in converting height to denominator is
absorbed by any positive epsilon, with an explicit real cutoff on log q. -/
theorem height_to_denominator (x : ℝ) (hx : |x| < 4) (H₀ J ε : ℝ)
    (hJ : 0 ≤ J) (hε : 0 < ε) (a : ℤ) (q : ℕ) (hq : 1 < q)
    (large : H₀ ≤ Real.log q) (loss : J * Real.log 5 < ε * Real.log q)
    (estimate : let h := Real.log (max |(a : ℝ)| (q : ℝ))
                H₀ ≤ h → Real.exp (-J * h) < |x - (a : ℝ) / q|) :
    (q:ℝ)^(-(J+ε)) < |x-(a:ℝ)/q| := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := zero_lt_one.trans hq1
  have bound := estimate (large.trans (Real.log_le_log hq0 (le_max_right _ _)))
  rw [Real.rpow_def_of_pos hq0]
  by_cases close : |x-(a:ℝ)/q| ≤ 1
  · have hratio : |(a:ℝ)/q| < 5 := by
      have := abs_sub_le ((a:ℝ)/q) x 0
      rw [sub_zero,sub_zero,abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hq0] at hratio
    have hmax : max |(a:ℝ)| (q:ℝ) ≤ 5*q :=
      max_le (le_of_lt ((div_lt_iff₀ hq0).mp hratio)) (by linarith)
    have hlog := Real.log_le_log (hq0.trans_le (le_max_right _ _)) hmax
    rw [Real.log_mul (by norm_num) hq0.ne'] at hlog
    apply lt_trans _ bound
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog hJ]
  · apply (Real.exp_lt_one_iff.mpr ?_).trans (lt_of_not_ge close)
    exact mul_neg_of_pos_of_neg (Real.log_pos hq1) (by linarith)

/-- Taking logarithms of the s=3 root inequality, including its degree and
Mahler terms. The positive distance excludes a zero polynomial value. -/
theorem diaz_log_weight (d : ℕ) (hd : 0 < d) (v R B τ : ℝ)
    (hv : 0 ≤ v) (far : Real.exp (-B) ≤ R)
    (diaz : R ^ 6 ≤ v ^ 3 * (2 : ℝ) ^ (3 * d) * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (τ * d)) :
    0 < v ∧ -Real.log v ≤ (d:ℝ)*τ/3 + 2*B + d*Real.log 2 + d*Real.log d/6 := by
  have hR := (Real.exp_pos _).trans_le far
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hv' : 0 < v := by
    rcases hv.eq_or_lt with he|h
    · rw [← he] at diaz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at diaz
      exact False.elim ((not_le.mpr (pow_pos hR 6)) diaz)
    · exact h
  have hl := Real.log_le_log (pow_pos hR 6) diaz
  have hlR := Real.log_le_log (Real.exp_pos _) far
  rw [Real.log_exp] at hlR
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_rpow hd',Real.log_exp] at hl
  push_cast at hl
  exact ⟨hv', by linarith⟩

/-- Strict margins on the three interpolation terms contradict the determinant
lower bound. The finite verifier supplies the two logarithmic margins. -/
theorem three_term_exclusion {a b c P : ℝ} (ha : a < Real.exp (-P) / 3)
    (hb : b < Real.exp (-P) / 3) (hc : c < Real.exp (-P) / 3) :
    ¬ Real.exp (-P) ≤ a+b+c := by linarith

/-- Finite interval pigeonholing, with the right endpoint in an extra bin. -/
theorem interval_pigeonhole {ι : Type*} [Fintype ι] (f : ι → ℝ) (W : ℝ)
    (hW : 0 < W) (n : ℕ) (hn : 0 < n) (hc : n + 1 < Fintype.card ι)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ W) :
    ∃ i j, i ≠ j ∧ |f i-f j| < W/n := by
  let g (i : ι) := (n:ℝ)*f i/W
  have h₀ i : 0 ≤ g i := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf i).1) hW.le
  have h₁ i : g i ≤ n := (div_le_iff₀ hW).mpr (by gcongr; exact (hf i).2)
  let bin (i : ι) : Fin (n+1) := ⟨⌊g i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (h₁ i))⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simpa)
  have he : ⌊g i⌋₊ = ⌊g j⌋₊ := congrArg Fin.val eq
  have a := Nat.floor_le (h₀ i)
  have b := Nat.floor_le (h₀ j)
  have c := Nat.lt_floor_add_one (g i)
  have d := Nat.lt_floor_add_one (g j)
  rw [he] at a c
  have hdist : |g i-g j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  dsimp [g] at hdist
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hW, abs_of_nonneg (Nat.cast_nonneg n),
    div_lt_one hW] at hdist
  exact ⟨i,j,ne,(lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by linarith)⟩

/-- Dirichlet's coefficient box for real polynomial evaluations. A nonzero
integer coefficient vector is returned; the endpoint bin is affordable for
at least two coefficients. -/
theorem dirichlet_box (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ a : Fin (D+1) → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ (H:ℤ)) ∧
      |∑ i, (a i:ℝ)*x^i.val| < (D+1:ℝ)/(H:ℝ)^D := by
  let f (w : Fin (D+1) → Fin (H+1)) := ∑ i, (w i : ℝ)*x^i.val
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have size : H^(D+1)+1 < (H+1)^(D+1) := by
    have hl : H^D < (H+1)^D := Nat.pow_lt_pow_left (Nat.lt_succ_self H) (Nat.ne_of_gt hD)
    have hpow : 1 ≤ H^D := Nat.one_le_pow _ _ hH
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right H (Nat.succ_le_of_lt hl)]
  obtain ⟨u,v,hne,hclose⟩ := interval_pigeonhole f ((D+1:ℝ)*H) (by positivity) (H^(D+1))
    (by positivity) (by simpa using size) (by
      intro w; constructor
      · exact sum_nonneg (fun _ _ ↦ by positivity)
      · calc
          _ ≤ ∑ _i : Fin (D+1), (H:ℝ)*1 := sum_le_sum (fun i _ ↦
            mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (w i).isLt)
              (pow_le_one₀ hx hx') (pow_nonneg hx _) (Nat.cast_nonneg _))
          _ = _ := by simp)
  refine ⟨fun i ↦ ((u i).val:ℤ)-(v i).val, ?_, ?_, ?_⟩
  · intro he
    apply hne
    funext i; apply Fin.ext
    have h := congrFun he i
    change ((u i).val:ℤ)-(v i).val = 0 at h
    omega
  · intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    change |((u i).val : ℤ)-(v i).val| ≤ (H:ℤ)
    rw [abs_le]; omega
  · push_cast
    simp_rw [sub_mul,sum_sub_distrib]
    apply hclose.trans_le
    push_cast; rw [pow_succ]
    field_simp
    exact le_rfl

/-- The full summation contradiction on the retained primitive factors.
The local inputs are distances to the Diaz-selected roots, values of the
individual factors, and their Mahler budgets. -/
theorem separated_factors_impossible {ι : Type*} (I : Finset ι)
    (e : ι → ℝ) (deg : ι → ℕ) (τ value dist : ι → ℝ)
    (D m K U c h β η : ℝ) (hD : 1 ≤ D) (hm : 0 < m) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (he : ∀ i ∈ I, 0 ≤ e i) (hd : ∀ i ∈ I, 0 < deg i ∧ (deg i : ℝ) ≤ D)
    (hτ : ∀ i ∈ I, 0 ≤ τ i) (hv : ∀ i ∈ I, 0 ≤ value i)
    (totalDeg : ∑ i ∈ I, e i * deg i ≤ D) (totalMass : ∑ i ∈ I, e i * τ i ≤ m * h)
    (weight : β * D * (m * h) ≤ ∑ i ∈ I, e i * (-Real.log (value i)))
    (far : ∀ i ∈ I, Real.exp (-(K * deg i * (h + 10) + c * K * τ i + Real.log 100)) ≤ dist i)
    (diaz : ∀ i ∈ I, (dist i) ^ 6 ≤ (value i) ^ 3 * (2 : ℝ) ^ (3 * deg i) *
           (deg i : ℝ) ^ ((deg i : ℝ) / 2) * Real.exp (τ i * deg i))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h)) : False := by
  let B (i : ι) := K*deg i*(h+10)+c*K*τ i+Real.log 100
  have hdeg (i : ι) (hi : i ∈ I) : (1:ℝ) ≤ deg i := by exact_mod_cast (hd i hi).1
  have number : ∑ i ∈ I, e i ≤ D := (sum_le_sum (fun i hi ↦
    le_mul_of_one_le_right (he i hi) (hdeg i hi))).trans totalDeg
  have cost := separation_cost I e (fun i ↦ (deg i:ℝ)) τ D m K U c h hK hc hh.le
    totalDeg totalMass number heightBudget (by linarith)
  have weighted := summed_diaz I e (fun i ↦ (deg i:ℝ)) τ (fun i ↦ -Real.log (value i))
    B D (m*h) β ((U*D+c*K*m)*h) hD he (fun i hi ↦ ⟨hdeg i hi,(hd i hi).2⟩) hτ
    totalDeg totalMass cost weight (fun i hi ↦ (diaz_log_weight (deg i) (hd i hi).1
      (value i) (dist i) (B i) (τ i) (hv i hi) (far i hi) (diaz i hi)).2)
  exact conversion_contradiction (by linarith) hm hh accept margin weighted

open Polynomial in
/-- The auxiliary integer polynomial before rounding the exponential height
budget. Landau's inequality supplies the Mahler bound. -/
theorem auxiliary_polynomial (D H : ℕ) (hD : 0 < D) (hH : 0 < H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.sqrt (D+1) * H ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < (D+1:ℝ)/(H:ℝ)^D := by
  obtain ⟨a, ha, hab, hsmall⟩ := dirichlet_box D H hD hH x hx hx'
  let P := ofFn (D+1) a
  have hdeg : P.natDegree ≤ D := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a)
  refine ⟨P, fun hp ↦ ha (injective_ofFn _ (hp.trans (ofFn_zero _).symm)), hdeg, ?_, ?_⟩
  · let Q := P.map (Int.castRingHom ℂ)
    have hqdeg : Q.natDegree ≤ D := natDegree_map_le.trans hdeg
    obtain ⟨i,hi⟩ := Q.exists_eq_supNorm
    have hn : Q.supNorm ≤ H := by
      rw [hi]
      dsimp only [Q, P]; rw [coeff_map]
      by_cases hlt : i < D+1
      · rw [ofFn_coeff_eq_val_of_lt a hlt]
        change ‖((a ⟨i,hlt⟩ : ℤ):ℂ)‖ ≤ H
        rw [Complex.norm_intCast]; exact_mod_cast hab ⟨i,hlt⟩
      · simp [ofFn_coeff_eq_zero_of_ge a (Nat.le_of_not_gt hlt)]
    apply Q.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
    gcongr
    exact Q.supNorm_nonneg
  · simpa [P,ofFn_eq_sum_monomial, eval₂_finsetSum,eval₂_monomial] using hsmall

open InnerProductSpace in
/-- Orthonormal change of basis has unit determinant norm. In the
Gram–Schmidt basis the column matrix is triangular, so bounds on projected
columns give a determinant estimate in the original orthonormal basis. -/
theorem projected_determinant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (f : Fin n → E) (hd : Module.finrank ℂ E = Fintype.card (Fin n))
    (budget : Fin n → ℝ)
    (proj : ∀ i, ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) i) (f i)‖ ≤ budget i) :
    ‖b.toBasis.det f‖ ≤ ∏ i, budget i := by
  let g := gramSchmidtOrthonormalBasis hd f
  have changeBasis : b.toBasis.det f = b.toBasis.det g * g.toBasis.det f := by
    conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
    rfl
  rw [changeBasis, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis,one_mul]
  change ‖(gramSchmidtOrthonormalBasis hd f).toBasis.det f‖ ≤ _
  rw [gramSchmidtOrthonormalBasis_det, norm_prod]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ proj i)

theorem quarter_minimum (m : ℕ) :
    Accepts 51798194527 3269750364 3269783062 4 m ↔ 40719172165 ≤ m := by
  unfold Accepts
  omega

theorem third_minimum (m : ℕ) :
    Accepts 30285331547 2547390562 2547416036 3 m ↔ 31660276516 ≤ m := by
  unfold Accepts
  omega

/-- The effective logarithmic-height estimate excludes every approximation
exponent strictly above J for all sufficiently large denominators. -/
theorem eventual_exponent {x H₀ J : ℝ} (hx : |x| < 4) (hJ : 0 ≤ J)
    (estimate : ∀ (a : ℤ) (q : ℕ), a.natAbs.Coprime q → 0 < q → H₀ ≤
        Real.log (max |(a : ℝ)| (q : ℝ)) →
      Real.exp (-J * Real.log (max |(a : ℝ)| (q : ℝ))) < |x - (a : ℝ) / q|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q → (q:ℝ)^(-(J+ε)) < |x-(a:ℝ)/q| := by
  let L := max H₀ (J*Real.log 5/ε)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp L)
  refine ⟨N+2,fun q hq a hred ↦ ?_⟩
  have hq' : 1 < q := by omega
  have hq₀ : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq'
  have hlog : L < Real.log q := by
    rw [← Real.exp_lt_exp, Real.exp_log hq₀]
    exact hN.trans_le (by exact_mod_cast (show N ≤ q by omega))
  apply height_to_denominator x hx H₀ J ε hJ hε a q hq'
    ((le_max_left _ _).trans hlog.le)
  · have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hlog)
    linarith
  · exact estimate a q hred (by omega)

/-- The rounded Dirichlet box at the finite height used in the conversion.
The single strict logarithmic margin is the first conversion inequality. -/
theorem finite_height_polynomial (D : ℕ) (hD : 0 < D) (x t β : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (margin : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.exp t ∧
      |P.eval₂ (Int.castRingHom ℝ) x| < Real.exp (-β*D*t) := by
  let R := Real.sqrt ((D:ℝ)+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log ((D:ℝ)+1) := Real.log_nonneg (by linarith)
  change Real.log (2*R) + _ < _ at margin
  have h2 : 2*R < Real.exp t := by
    rw [← Real.exp_log (show 0 < 2*R by positivity), Real.exp_lt_exp]
    nlinarith [div_nonneg hlog hd.le, mul_nonneg hβ ht]
  let H := ⌊Real.exp t/R⌋₊
  have floor_lo := Nat.lt_floor_add_one (Real.exp t/R)
  change Real.exp t/R < (H:ℝ)+1 at floor_lo
  have hratio : 2 < Real.exp t/R := (lt_div_iff₀ hR).mpr h2
  have hH : 0 < H := by
    by_contra! h
    have hz : H = 0 := by omega
    rw [hz, Nat.cast_zero, zero_add] at floor_lo
    linarith
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hhalf : Real.exp t/(2*R) ≤ H := by
    rw [div_mul_eq_div_div_swap]
    linarith [show (1:ℝ) ≤ H by exact_mod_cast hH]
  obtain ⟨P,hP,hdeg,hM,hval⟩ := auxiliary_polynomial D H hD hH x hx hx'
  refine ⟨P,hP,hdeg,hM.trans ?_,hval.trans_le ?_⟩
  · have hh := Nat.floor_le (show 0 ≤ Real.exp t/R by positivity)
    exact (mul_comm R (H:ℝ)) ▸ (le_div_iff₀ hR).mp hh
  · have lower := Real.log_le_log (show 0 < Real.exp t/(2*R) by positivity) hhalf
    rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp] at lower
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    nlinarith [(div_lt_iff₀ hd).mp (show Real.log ((D:ℝ)+1)/D < (1-β)*t-Real.log (2*R) by linarith),
      mul_le_mul_of_nonneg_left lower hd.le]

/-- On the two conversion charts the monomial of degree n has a
difference quotient bounded by the geometric sum 1+2+...+2^(n-1). -/
theorem chart_power (z x : ℂ) (hz : ‖z‖ ≤ 2) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖z^n-x^n‖ ≤ ((2:ℝ)^n-1)*‖z-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := norm_add_le (z*(z^n-x^n)) ((z-x)*x^n)
    rw [← show z*z^n+x^n*(-x) = z*(z^n-x^n)+(z-x)*x^n by ring] at h₁
    simp only [norm_mul,norm_pow] at h₁
    have h₂ := mul_le_mul hz ih (norm_nonneg _) (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx (n :=
      n)) (norm_nonneg (z-x))
    rw [show z^(n+1)-x^(n+1) = z*z^n+x^n*(-x) by ring,pow_succ (2:ℝ)]
    linarith

/-- Both polynomial charts at once, in the complex sup norm. -/
theorem conversion_charts (z x v y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4)
    (near : ‖z - x‖ ≤ 1) :
    let R := 100*max ‖z-x‖ ‖v-y‖
    (‖z^3*v-x^3*y‖ ≤ R ∧ ‖2*z^4-2*x^4‖ ≤ R) ∧
    (‖2*z^2*v/3-2*x^2*y/3‖ ≤ R ∧ ‖8*z^3/9-8*x^3/9‖ ≤ R) := by
  have hz : ‖z‖ ≤ 2 := by linarith [show ‖z‖ ≤ ‖z-x‖ + ‖x‖ by simpa using norm_add_le (z-x) x]
  let R := max ‖z-x‖ ‖v-y‖
  have hr₁ : ‖z-x‖ ≤ R := le_max_left _ _
  have hr₂ : ‖v-y‖ ≤ R := le_max_right _ _
  have hr : 0 ≤ R := (norm_nonneg _).trans hr₁
  have prod (n : ℕ) : ‖z^n*v-x^n*y‖ ≤ (2:ℝ)^n*R+((2:ℝ)^n-1)*R*4 := by
    rw [show z^n*v-x^n*y = z^n*(v-y)+(z^n-x^n)*y by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    have hp : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz n) hr₂ (norm_nonneg _) (by
        positivity))
      (mul_le_mul ((chart_power z x hz hx n).trans (mul_le_mul_of_nonneg_left hr₁ hp)) hy
          (norm_nonneg _) (mul_nonneg hp hr))
  have p₂ := prod 2; have p₃ := prod 3
  have d₃ := chart_power z x hz hx 3; have d₄ := chart_power z x hz hx 4
  change (_ ≤ 100*R ∧ _ ≤ 100*R) ∧ (_ ≤ 100*R ∧ _ ≤ 100*R)
  rw [show 2*z^4-2*x^4 = 2*(z^4-x^4) by ring,
      show 2*z^2*v/3-2*x^2*y/3 = 2*(z^2*v-x^2*y)/3 by ring,
      show 8*z^3/9-8*x^3/9 = 8*(z^3-x^3)/9 by ring]
  norm_num [norm_div,norm_mul] at *
  constructor <;> constructor <;> linarith

/-- A degree and log-Mahler cost adds exactly over irreducible factors.
Integer content can only increase the absolute value at the evaluation
point. The induction also handles repeated irreducibles. -/
theorem integer_factor_separation (x A B : ℝ) (hB : 0 ≤ B) (D : ℕ) (P : Polynomial ℤ)
    (factor : ∀ Q : Polynomial ℤ, Q ∣ P → Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        |Q.eval₂ (Int.castRingHom ℝ) x|) (hp : P ≠ 0) (hd : P.natDegree ≤ D) :
    Real.exp (-(A*P.natDegree+B*Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      |P.eval₂ (Int.castRingHom ℝ) x| := by
  let good (Q : Polynomial ℤ) := Real.exp (-(A*Q.natDegree+
      B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤ |Q.eval₂ (Int.castRingHom ℝ) x|
  have const (Q : Polynomial ℤ) (nz : Q ≠ 0) (deg : Q.natDegree = 0) : good Q := by
    have h₁ := Polynomial.one_le_mahlerMeasure_of_ne_zero nz
    have hv : 1 ≤ |Q.eval₂ (Int.castRingHom ℝ) x| := by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, Q = Polynomial.C c :=
        ⟨_,Polynomial.eq_C_of_natDegree_eq_zero deg⟩
      have hn : c ≠ 0 := by intro h; simp [hc,h] at nz
      rw [hc,Polynomial.eval₂_C]
      change (1:ℝ) ≤ |(c:ℝ)|
      exact_mod_cast (Int.one_le_abs hn)
    change Real.exp _ ≤ _
    apply le_trans _ hv
    rw [deg,Nat.cast_zero,mul_zero,zero_add]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hB (Real.log_nonneg h₁)))
  change good P
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ Q h => exact const Q hp (Polynomial.natDegree_eq_zero_of_isUnit h)
  | h₃ Q R nz pr ih =>
    have de := Polynomial.natDegree_mul pr.ne_zero nz
    rw [de] at hd
    have hQ := ih (fun F hf ↦ factor F (dvd_mul_of_dvd_right hf R)) nz (by omega)
    have hR : good R := by
      by_cases h : R.natDegree = 0
      · exact const R pr.ne_zero h
      · exact factor R (dvd_mul_right R Q) pr.irreducible (Nat.pos_of_ne_zero h) (by omega)
    have pos (F : Polynomial ℤ) (hne : F ≠ 0) : 0 < (F.map (Int.castRingHom ℂ)).mahlerMeasure :=
      lt_of_lt_of_le zero_lt_one (Polynomial.one_le_mahlerMeasure_of_ne_zero hne)
    dsimp only [good] at *
    rw [de,Nat.cast_add,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,Real.log_mul (pos R
        pr.ne_zero).ne' (pos Q nz).ne',
      Polynomial.eval₂_mul,abs_mul]
    rw [show -(A*((R.natDegree:ℝ)+Q.natDegree)+B*(Real.log ((R.map (Int.castRingHom
        ℂ)).mahlerMeasure)+
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) =
      -(A*R.natDegree+B*Real.log ((R.map (Int.castRingHom ℂ)).mahlerMeasure)) +
      -(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)) by ring,Real.exp_add]
    exact mul_le_mul hR hQ (Real.exp_pos _).le (abs_nonneg _)

/-- Pigeonholing and integer factorization together force one nonconstant
irreducible factor through every admissible linear degree/height budget. -/
theorem small_irreducible (D : ℕ) (hD : 0 < D) (x t β A B : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * t)
    (budget : A * D + B * t ≤ β * D * t) :
    ∃ Q : Polynomial ℤ, Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ t ∧
      |Q.eval₂ (Int.castRingHom ℝ) x| <
        Real.exp (-(A*Q.natDegree+B*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) := by
  obtain ⟨P,hp,hd,hm,hv⟩ := finite_height_polynomial D hD x t β hx hx' hβ ht box
  let τ (Q : Polynomial ℤ) := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  have pos (Q : Polynomial ℤ) (nz : Q ≠ 0) : 0 < (Q.map (Int.castRingHom ℂ)).mahlerMeasure :=
    zero_lt_one.trans_le (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)
  have mass : τ P ≤ t := (Real.log_le_iff_le_exp (pos P hp)).mpr hm
  by_contra! none
  have allFactors (Q : Polynomial ℤ) (div : Q ∣ P) (irr : Irreducible Q) (h₁ : 0 < Q.natDegree)
      (h₂ : Q.natDegree ≤ D) : Real.exp (-(A*Q.natDegree+B*τ Q)) ≤ |Q.eval₂ (Int.castRingHom ℝ)
          x| := by
    apply none Q irr h₁ h₂
    apply le_trans _ mass
    obtain ⟨R,eq⟩ := div
    have nz : R ≠ 0 := by intro hz; simp [eq,hz] at hp
    dsimp [τ]; rw [eq,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,
      Real.log_mul (pos Q irr.ne_zero).ne' (pos R nz).ne']
    linarith [Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero nz)]
  have bound := integer_factor_separation x A B hB D P allFactors hp hd
  apply (not_lt_of_ge bound) (hv.trans_le ?_)
  apply Real.exp_le_exp.mpr
  have hd' : (P.natDegree:ℝ) ≤ D := by exact_mod_cast hd
  change -β*D*t ≤ -(A*P.natDegree+B*τ P)
  linarith [mul_le_mul_of_nonneg_left hd' hA,mul_le_mul_of_nonneg_left mass hB]

/-- The summed Diaz conversion as a statement about an actual algebraic
root. Only the classical s=3 root inequality enters the construction of
the root; all other premises are scalar margins of the certificate. -/
theorem conversion_root (D : ℕ) (x m h β η U K c : ℝ)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)) :
    ∃ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ D ∧
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h ∧ Q.eval₂ (Int.castRingHom ℂ) z
          = 0 ∧
      ‖(x:ℂ)-z‖ < Real.exp (-(K*Q.natDegree*(h+10)+c*K*
        Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)+Real.log 100)) := by
  let ℓ := Real.log 2+Real.log D/6
  let A := 2*U*h+ℓ
  let B := (D:ℝ)/3+2*c*K
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hl : 0 ≤ ℓ := by dsimp [ℓ]; positivity [Real.log_nonneg hd]
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have cost := lt_of_not_ge (conversion_contradiction (by linarith : 0 < (D:ℝ)) hm hh accept margin)
  have bud : A*D+B*(m*h) ≤ β*D*(m*h) := by dsimp [A,B,ℓ]; nlinarith [cost]
  obtain ⟨Q,irr,hq,hqd,mass,small⟩ := small_irreducible D hD x (m*h) β A B hx hx' hβ
    (mul_pos hm hh).le ha hb box bud
  let d : ℝ := Q.natDegree
  let τ := Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)
  let v := |Q.eval₂ (Int.castRingHom ℝ) x|
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hτ : 0 ≤ τ := Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero irr.ne_zero)
  have hq' : 1 ≤ d := by dsimp [d]; exact_mod_cast hq
  have hqd' : d ≤ D := by dsimp [d]; exact_mod_cast hqd
  change v < Real.exp (-(A*d+B*τ)) at small
  obtain ⟨z,hz,dz⟩ := diaz Q irr hq (small.le.trans (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb hτ)))))
  refine ⟨Q,z,irr,hq,hqd,mass,hz,?_⟩
  by_contra! far
  obtain ⟨vp,w⟩ := diaz_log_weight Q.natDegree hq v _ C τ (abs_nonneg _) far dz
  have hs := (Real.log_lt_iff_lt_exp vp).mpr small
  change -Real.log v ≤ d*τ/3+2*C+d*Real.log 2+d*Real.log d/6 at w
  have boundC : C ≤ U*d*h+c*K*τ := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left heightBudget (show 0 ≤ d by linarith),
      mul_nonneg (sub_nonneg.mpr hq') (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 100))]
  have logBound := Real.log_le_log (by linarith : 0 < d) hqd'
  dsimp [A,B,ℓ] at hs
  nlinarith [mul_le_mul_of_nonneg_right hqd' hτ,
    mul_le_mul_of_nonneg_left logBound (show 0 ≤ d by linarith)]

/-- The local norm appearing in the square or hexagonal period chart. -/
noncomputable def chartDistance (square : Bool) (z x v y : ℂ) : ℝ :=
  if square then max ‖z^3*v-x^3*y‖ ‖2*z^4-2*x^4‖
  else max ‖2*z^2*v/3-2*x^2*y/3‖ ‖8*z^3/9-8*x^3/9‖

/-- A separated chart and a root at the precision furnished by
`conversion_root` force separation in the second coordinate. -/
theorem chart_separation (square : Bool) (z x v y : ℂ) (d τ K c U D m h : ℝ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 4) (hh : 0 < h) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hd : 1 ≤ d) (hD : d ≤ D) (hτ : 0 ≤ τ) (mass : τ ≤ m * h)
    (height : 10 * K + Real.log 100 ≤ (U - K) * h)
    (close : ‖x - z‖ < Real.exp (-(K * d * (h + 10) + c * K * τ + Real.log 100)))
    (sep : Real.exp (-(K * d * (h + 10) + c * K * τ)) ≤ chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < ‖v-y‖ := by
  let C := K*d*(h+10)+c*K*τ+Real.log 100
  have hlg : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hd₀ : 0 ≤ d := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbudget : C < (U*D+c*K*m+1)*h := by
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left height hd₀, mul_nonneg (sub_nonneg.mpr hd) hlg,
      mul_nonneg (mul_nonneg hU hh.le) (sub_nonneg.mpr hD),
      mul_le_mul_of_nonneg_left mass (mul_nonneg hc hK)]
  by_contra! hv
  have nearv : ‖v-y‖ < Real.exp (-C) := hv.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  rw [norm_sub_rev] at close
  change ‖z-x‖ < Real.exp (-C) at close
  have ch := conversion_charts z x v y hx hy (close.le.trans (Real.exp_le_one_iff.mpr (by
      linarith)))
  have upper : chartDistance square z x v y ≤ 100*max ‖z-x‖ ‖v-y‖ := by
    cases square <;> simp only [chartDistance, Bool.false_eq_true, ite_false, ite_true,
        max_le_iff] <;> tauto
  have strict := (sep.trans upper).trans_lt (mul_lt_mul_of_pos_left (max_lt close nearv) (by
      norm_num : (0:ℝ) < 100))
  have eqn : 100*Real.exp (-C) = Real.exp (-(K*d*(h+10)+c*K*τ)) := by
    calc
      _ = Real.exp (Real.log 100+(-C)) := by rw [Real.exp_add,Real.exp_log (by norm_num :
          (0:ℝ)<100)]
      _ = _ := by congr 1; dsimp [C]; ring
  exact (lt_irrefl _) (strict.trans_eq eqn)

/-- Section 6 from chart separation on algebraic roots to a scalar approximation bound.
The height-adjusted separation premise is the arithmetic application of Proposition 6. -/
theorem separation_to_approximation (D : ℕ) (square : Bool) (x y v m h β η U K c : ℝ) (hy : |y| ≤ 4)
    (hD : 0 < D) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (box : Real.log (2 * Real.sqrt (D + 1)) + Real.log (D + 1) / D < (1 - β) * (m * h))
    (heightBudget : 10 * K + Real.log 100 ≤ (U - K) * h)
    (accept : U * D + c * K * m + 1 < η * D * m)
    (margin : 2 * η < β - 1 / 3 - (Real.log 2 + Real.log D / 6) / (m * h))
    (diaz : ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree))
    (separation : ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
      Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z
          = 0 →
      Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
        chartDistance square z x v y) :
    Real.exp (-((U*D+c*K*m+1)*h)) < |v-y| := by
  obtain ⟨Q,z,irr,dpos,dbound,mass,hroot,close⟩ :=
    conversion_root D x m h β η U K c hD hx hx' hm hh hβ hK hc hU box heightBudget accept margin
        diaz
  have h := chart_separation square z (x:ℂ) (v:ℂ) (y:ℂ) _ _ K c U D m h
    (by simpa [abs_of_nonneg hx]) (by simpa using hy) hh hK hc hU (by exact_mod_cast dpos)
    (by exact_mod_cast dbound) (Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero
        irr.ne_zero)) mass
    heightBudget close (separation Q z irr dpos dbound mass hroot)
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

/-- A certificate row excludes a proposed approximation at every admissible
height. Multiplication by the actual t (rather than its lower bound) keeps
the logarithmic margin strict in each of the three determinant terms. -/
theorem row_exclusion {t tmin H b S P Pbar g O G V₀ V₁ δ M₁ G₀ E₀ E₁ : ℝ}
    (tm : 0 < tmin) (ht : tmin ≤ t) (hb : 0 < b) (scale : t ≤ b * H) (slope : 0 ≤ S)
    (pcost : P ≤ Pbar * t) (outer : M₁ ≤ Real.exp (O * t))
    (hg : G₀ ≤ Real.exp (G * t)) (he₀ : E₀ ≤ Real.exp (V₀ * t)) (he₁ : E₁ ≤ Real.exp (V₁ * t))
    (e₀pos : 0 ≤ E₀) (δpos : 0 ≤ δ)
    (det : Real.exp (-P) ≤ Real.exp (-g * t) * M₁ + δ * (G₀ * E₀ + E₁))
    (cell₁ : Pbar + O + Real.log 3 / tmin < g)
    (cell₂ : Pbar + max (G + V₀) V₁ + Real.log 3 / tmin < S / b) :
    Real.exp (-S*H) < δ := by
  by_contra! close
  have tp := tm.trans_le ht
  have lpos := Real.log_pos (by norm_num : (1:ℝ)<3)
  have lg : Real.log 3 ≤ Real.log 3/tmin*t := by
    rw [div_mul_eq_mul_div]; apply (le_div_iff₀ tm).mpr
    exact mul_le_mul_of_nonneg_left ht lpos.le
  have sh : S/b*t ≤ S*H := by
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hb).mpr
    nlinarith [mul_le_mul_of_nonneg_left scale slope]
  have e₁ : -g*t+O*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₁ tp]
  have e₂ : -S*H+G*t+V₀*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₂ tp, mul_le_mul_of_nonneg_right (le_max_left (G+V₀)
        V₁) tp.le]
  have e₃ : -S*H+V₁*t < -P-Real.log 3 := by
    nlinarith [mul_lt_mul_of_pos_right cell₂ tp, mul_le_mul_of_nonneg_right (le_max_right (G+V₀)
        V₁) tp.le]
  have split : Real.exp (-P-Real.log 3) = Real.exp (-P)/3 := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<3)]
  have a : Real.exp (-g*t)*M₁ < Real.exp (-P)/3 := by
    apply (mul_le_mul_of_nonneg_left outer (Real.exp_pos _).le).trans_lt
    rw [← Real.exp_add,← split]; exact Real.exp_lt_exp.mpr e₁
  have bterm : δ*(G₀*E₀) < Real.exp (-P)/3 := by
    apply ((mul_le_mul_of_nonneg_left (mul_le_mul hg he₀ e₀pos (Real.exp_pos _).le) δpos).trans
        (mul_le_mul_of_nonneg_right close (by positivity))).trans_lt
    rw [← Real.exp_add,← Real.exp_add,← split]; apply Real.exp_lt_exp.mpr; linarith
  have cterm : δ*E₁ < Real.exp (-P)/3 := by
    apply ((mul_le_mul_of_nonneg_left he₁ δpos).trans (mul_le_mul_of_nonneg_right close
        (Real.exp_pos _).le)).trans_lt
    rw [← Real.exp_add,← split]; exact Real.exp_lt_exp.mpr e₃
  nlinarith
open scoped Classical in
open NumberField in
/-- Isolating the distinguished place in the number-field product formula.
The input budget is the product over the *other* places. The multiplicity
of the chosen real or complex place is retained until the last step. -/
theorem distinguished_place_lower {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (x : K) (hx : x ≠ 0) (H : ℝ) (hH : 0 ≤ H)
    (other : (∏ v ∈ (univ.erase w), v x ^ InfinitePlace.mult v) *
      (∏ᶠ v : FinitePlace K, v x) ≤ Real.exp H) : -H ≤ Real.log (w x) := by
  classical
  have prod := NumberField.prod_abs_eq_one hx
  have hsplit := prod_erase_mul (univ : Finset (InfinitePlace K))
    (fun v ↦ v x ^ InfinitePlace.mult v) (mem_univ w)
  rw [← hsplit] at prod
  have combined : (w x ^ InfinitePlace.mult w)*((∏ v ∈ univ.erase w, v x ^ InfinitePlace.mult v)*
      (∏ᶠ v : FinitePlace K, v x)) = 1 := by convert prod using 1; ring
  have wp : 0 < w x := by
    rw [← InfinitePlace.norm_embedding_eq]; exact norm_pos_iff.mpr ((map_ne_zero _).mpr hx)
  have hle := mul_le_mul_of_nonneg_left other (pow_nonneg wp.le (InfinitePlace.mult w))
  rw [combined] at hle
  have hlog := Real.log_le_log zero_lt_one hle
  rw [Real.log_one,Real.log_mul (pow_ne_zero _ wp.ne') (Real.exp_ne_zero _),
    Real.log_pow,Real.log_exp] at hlog
  by_cases pos : 0 ≤ Real.log (w x)
  · linarith
  · have mult : (1:ℝ) ≤ InfinitePlace.mult w := InfinitePlace.one_le_mult
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mult) (le_of_not_ge pos)]

end GammaMeasure
