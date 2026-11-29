module
public import GammaChartContact
public import Mathlib.Algebra.Polynomial.Bivariate

/-! Passing from irreducible factors to a rank estimate keeps both degrees,
including their multiplicities. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Polynomial
abbrev BiPoly := Polynomial (Polynomial ℂ)

theorem swap_coefficients (Q : BiPoly) (i j : ℕ) :
    ((Bivariate.swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add,ha,hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add] using congrArg₂ (·+·) ha hb
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n=i <;> by_cases hm : m=j <;> simp [hn,hm]

theorem horizontal_degree (Q : BiPoly) (a : ℕ) :
    (Bivariate.swap Q).natDegree ≤ a ↔ ∀ i, (Q.coeff i).natDegree ≤ a := by
  constructor
  · intro h i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [← swap_coefficients,natDegree_le_iff_coeff_eq_zero.mp h n hn,coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [swap_coefficients,coeff_zero,natDegree_le_iff_coeff_eq_zero.mp (h i) n hn]

/-- A finite bound for all prescribed contact orders forces each of the
evaluated power series to be nonzero, even if only one row is tested. -/
theorem finite_contact {M K : ℕ} (f : Fin M → PowerSeries ℂ)
    (h : ∀ e : Fin M → ℕ, (∀ i, PowerSeries.X^(e i) ∣ f i) → ∑ i, e i ≤ K) :
    (∀ i, f i ≠ 0) ∧ ∑ i, (f i).order.toNat ≤ K := by
  constructor
  · intro i hi
    let e (j : Fin M) := if i=j then K+1 else 0
    have he (j : Fin M) : PowerSeries.X^(e j) ∣ f j := by
      by_cases hj : i=j
      · subst j
        simp [e,hi]
      · simp [e,hj]
    have bound := h e he
    simp [e] at bound
  · exact h _ fun i => PowerSeries.X_pow_order_dvd

/-- The budget is additive in both degrees for a fixed vertical cap b.
This formulation permits any number of repeated factors. -/
theorem product_contact {M b : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (hp : P ≠ 0) (hy : P.natDegree ≤ b) :
    (∀ i, E i P ≠ 0) ∧ ∑ i, (E i P).order.toNat ≤
      4*b*(Bivariate.swap P).natDegree + 3*P.natDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit P u =>
    refine ⟨fun i => (u.map (E i)).ne_zero,?_⟩
    simp [PowerSeries.order_zero_of_isUnit (u.map (E _))]
  | mul P Q hp₀ hq ih =>
    rw [Polynomial.natDegree_mul hq.ne_zero hp₀] at hy
    obtain ⟨pn,pb⟩ := ih hp₀ (by omega)
    obtain ⟨qn,qb⟩ := fac Q hq (by omega)
    refine ⟨fun i => by rw [map_mul]; exact mul_ne_zero (qn i) (pn i),?_⟩
    simp only [map_mul,PowerSeries.order_mul,Polynomial.natDegree_mul hq.ne_zero hp₀,
      Polynomial.natDegree_mul (fun h => hq.ne_zero (Bivariate.swap.injective (h.trans (map_zero
          _).symm)))
        (fun h => hp₀ (Bivariate.swap.injective (h.trans (map_zero _).symm)))]
    simp only [ENat.toNat_add (PowerSeries.order_eq_top.not.mpr (qn _))
      (PowerSeries.order_eq_top.not.mpr (pn _)),Finset.sum_add_distrib]
    nlinarith

/-- The bidegree test for a nonzero common kernel vector. -/
theorem polynomial_rank_test {M a b T : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T) (jets : ∀ i, PowerSeries.X^T ∣ E i P) : P = 0 := by
  by_contra hn
  obtain ⟨nz,budget⟩ := product_contact E fac P hn byDeg
  have lower (i : Fin M) : T ≤ (E i P).order.toNat := by
    have ho := PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp (jets i))
    rw [← ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr (nz i))] at ho
    exact_mod_cast ho
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hh := (horizontal_degree P a).mpr ax
  nlinarith [Nat.mul_le_mul_left (4*b) hh]

open PowerSeries in
theorem chart_kernel {M a b T ν : ℕ} (x : ℂ⟦X⟧) (z : Fin M → ℂ⟦X⟧) (u : ℂ)
    (hx : constantCoeff x = u) (hν : (x - PowerSeries.C u).order = ν)
    (horizontal : ν * M ≤ 4 * b)
    (factor : ∀ (Q : BiPoly), Irreducible Q → Q.natDegree ≠ 0 → ∀ e : Fin M → ℕ,
      (∀ i, PowerSeries.X^(e i) ∣ Q.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) →
        ∑ i, e i ≤ 4*(Bivariate.swap Q).natDegree*Q.natDegree + 2*Q.natDegree + min M Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T)
    (jets : ∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) : P = 0 := by
  let E (i : Fin M) := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom PowerSeries.C x) (z i)
  apply polynomial_rank_test E _ P ax byDeg cutoff jets
  intro Q irr hQ
  by_cases ho : Q.natDegree=0
  · obtain ⟨p,hp⟩ : ∃ p : Polynomial ℂ, Q = Polynomial.C p := ⟨_,eq_C_of_natDegree_eq_zero ho⟩
    have pn : p ≠ 0 := by intro hh; exact irr.ne_zero (by simp [hp,hh])
    have ord (i : Fin M) : (E i Q).order = (p.rootMultiplicity u * ν : ℕ) := by
      rw [hp]; change (Polynomial.eval₂ (eval₂RingHom PowerSeries.C x) (z i) (Polynomial.C
          p)).order = _
      rw [Polynomial.eval₂_C]
      exact horizontal_contact x u ν hx hν p pn
    refine ⟨fun i h => ?_,?_⟩
    · have hh := ord i
      rw [h,PowerSeries.order_zero] at hh
      exact (ENat.natCast_ne_top _ hh.symm).elim
    simp_rw [ord]
    simp only [ENat.toNat_natCast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ho,mul_zero,add_zero]
    rw [hp,Bivariate.swap_C,Polynomial.natDegree_map_eq_of_injective
        (Polynomial.C_injective (R:=ℂ))]
    have hm : p.rootMultiplicity u ≤ p.natDegree := by
      simpa using Polynomial.natDegree_le_of_dvd ((p.pow_rootMultiplicity_dvd u)) pn
    calc M*(p.rootMultiplicity u*ν) = (ν*M)*p.rootMultiplicity u := by ring
         _ ≤ _ := Nat.mul_le_mul horizontal hm
  · apply finite_contact (fun i => E i Q)
    intro e he
    have v := factor Q irr ho e he
    have deg := Nat.mul_le_mul_left (4*(Bivariate.swap Q).natDegree) hQ
    nlinarith [min_le_right M Q.natDegree]

open PowerSeries in
theorem hex_kernel_trivial {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C PowerSeries.X)
        (PowerSeries.C Complex.I * hexVertical (rows i) ε β α)) : P = 0 := by
  apply chart_kernel (ν:=1) _ _ 0 (by simp) (by simp) (by omega) _ P ax byDeg cutoff jets
  intro Q ir hb e he
  exact EllipticModel.hex_factor_orders α β ε hε hβ Q ir hb _ M
    ((horizontal_degree Q _).mp le_rfl) rows hr e he

open PowerSeries in
theorem square_kernel_trivial {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β : ℂ) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C (squareHorizontal.map (Int.castRingHom ℂ)))
        (PowerSeries.C Complex.I * squareVertical (rows i) β α)) : P = 0 := by
  let F := PowerSeries.map (Int.castRingHom ℂ)
  let V := F squareBranch
  have h₀ : constantCoeff V=0 := by
    change PowerSeries.constantCoeff (PowerSeries.map _ squareBranch)=0
    rw [← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply,
      square_branch_origin,map_zero]
  have curve := congrArg F square_branch_cubic
  simp only [map_mul,map_pow,map_one,map_sub,map_ofNat] at curve
  rw [show F PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at curve
  change V*(1-V)*(1-2*V)=PowerSeries.X^2 at curve
  have ord (s : ℂ⟦X⟧) (h : constantCoeff s≠0) : s.order=0 :=
    order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  have hv := congrArg PowerSeries.order curve
  rw [order_mul,order_mul,ord (1-V) (by simp [h₀]),ord (1-2*V) (by simp [h₀]),
    add_zero,add_zero,order_X_pow] at hv
  have hX : F squareHorizontal = 1 - 2 * V := by
    simp only [F, V, squareHorizontal, map_sub, map_mul, map_ofNat, map_one]
  apply chart_kernel (ν:=2) (F squareHorizontal) _ 1 (by simp [hX,h₀]) _ (by omega) _ P ax byDeg
      cutoff jets
  · rw [hX,map_one,show 1-2*V-1=(-2)*V by ring,order_mul,ord (-2) (by
      simp only [map_neg,map_ofNat]; norm_num),zero_add]
    exact hv
  · intro Q ir hb e he
    exact EllipticModel.square_factor_orders α β hβ Q ir hb _ M
      ((horizontal_degree Q _).mp le_rfl) rows hr e he

end GammaMeasure
