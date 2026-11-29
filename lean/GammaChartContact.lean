module
public import GammaFormalContact
public import GammaTorsionValues

/-! Per-factor contact estimates for the two explicit integral chart series. -/
@[expose] public noncomputable section
open PowerSeries Complex
namespace GammaMeasure.EllipticModel

private theorem chart_coord (L : PeriodPair) {x y : Series} (h) (p : Polynomial ℂ) :
    formalChart L x y h (coord L p) = Polynomial.aeval x p := by unfold formalChart coord; simp
private theorem chart_ordinate (L : PeriodPair) {x y : Series} (h) :
    formalChart L x y h (ordinate L) = y := by unfold formalChart ordinate; simp

theorem hex_factor_orders (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂ (Polynomial.eval₂RingHom CC X)
      (CC I * hexVertical (rows j) ε β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.equianharmonic
  let B := hexKernel ℂ
  let A : Series := 1-CC 4*X^3
  let r := CC (I*ε)*A*B
  let y := CC (1/2)*r
  have H : A*B^2=1 := hex_kernel_square
  have const : CC (I*ε)^2 = -1 := by rw [← map_pow,mul_pow,I_sq,hε]; simp
  have half : (CC (1/2))^2 * 4 = 1 := by
    simpa only [map_mul,map_pow,map_ofNat,map_one] using
      congrArg CC (show (1/2:ℂ)^2*4=1 by norm_num)
  have hcurve : y^2 = X^3+CC (-L.g₂/4)*X+CC (-L.g₃/4) := by
    dsimp only [L]
    simp only [CM.hex_invariants.1,CM.hex_invariants.2,neg_zero,zero_div,map_zero,zero_mul,add_zero]
    change (CC (1/2)*(CC (I*ε)*A*B))^2 = _
    rw [mul_pow,mul_pow,mul_pow,const]
    have hc : CC (-1/4) = -(CC (1/2)^2) := by rw [← map_pow,← map_neg]; congr 1; norm_num
    rw [hc]
    dsimp only [A] at H ⊢
    simp only [map_ofNat] at H ⊢
    linear_combination -(CC (1/2))^2*(1-4*X^3)*H + X^3 * half
  let φ := formalChart L X y hcurve
  have φx := chart_coord L hcurve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC X) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * hexVertical (rows i) ε β α
  apply contact_at_chart L φ X y r α φx (chart_ordinate L hcurve) _ (coord L Polynomial.X)
    (by rw [φx,Polynomial.aeval_X]) Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply hex_distinct_rows ε β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    change derivative (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,hex_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (CC (I*ε)*A*B) = _
    rw [map_mul]
    have K : (CC I)^2 * (CC ε)^2 = -1 := by rw [← map_pow,← map_pow,I_sq,hε]; simp
    linear_combination (X+CC α)*A*B^2*K - (X+CC α)*H
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i
  · rw [derivative_X,one_mul]
    change r = 2*(CC (1/2)*r)
    rw [← mul_assoc,show (2:Series)*CC (1/2)=1 from by
      simpa only [map_mul,map_ofNat,map_one] using congrArg CC (show (2:ℂ)*(1/2)=1 by
        norm_num),one_mul]

theorem square_factor_orders (α β : ℂ) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂
      (Polynomial.eval₂RingHom CC (squareHorizontal.map (Int.castRingHom ℂ)))
      (CC I * squareVertical (rows j) β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.lemniscatic
  let T := squareBranch.map (Int.castRingHom ℂ)
  let x := squareHorizontal.map (Int.castRingHom ℂ)
  let y : Series := 2 * CC I * X
  let J : Series := 1-6*T+6*T^2
  let r := -CC I * J
  have hi : (CC I)^2 = -1 := by rw [← map_pow,I_sq]; simp
  have H := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at H
  change T*(1-T)*(1-2*T) = X^2 at H
  have hx : x=1-2*T := by simp only [x,T,squareHorizontal,map_sub,map_one,map_mul,map_ofNat]
  have curve : y^2=x^3+CC (-L.g₂/4)*x+CC (-L.g₃/4) := by
    dsimp only [L]
    rw [CM.square_invariants.1,CM.square_invariants.2,hx]
    norm_num
    dsimp only [y]
    linear_combination 4*H+4*X^2*hi
  let φ := formalChart L x y curve
  have φx := chart_coord L curve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC x) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * squareVertical (rows i) β α
  let u := coord L (Polynomial.C (1/(2*I))) * ordinate L
  have param : φ u = X := by
    simp only [φ, u, map_mul, chart_coord, chart_ordinate, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply, y]
    have h : CC (1/(2*I))*2*CC I=1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg CC (show 1/(2*I)*2*I=1 by field_simp)
    linear_combination X*h
  have xd : derivative x*r=2*y := by
    have H' := congrArg (PowerSeries.derivative (R:=ℂ)) H
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, zero_sub,
        neg_add_rev, mul_neg, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
        derivative_X, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at H'
    rw [hx]
    simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, zero_sub,
        neg_add_rev, neg_mul, mul_neg, r, J, y]
    have h₂ : derivative (2:Series) = 0 := by simpa only [map_ofNat] using (derivative_C :
        derivative (PowerSeries.C (2:ℂ)) = 0)
    rw [h₂] at H' ⊢
    linear_combination 2*CC I * H'
  apply contact_at_chart L φ x y r α φx (chart_ordinate L curve) xd u param Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply square_distinct_rows β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
    simp only [squareJacobian,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat] at inv
    change J * squareRate.map (Int.castRingHom ℂ)=1 at inv
    change derivative (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,square_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (-CC I*J) = -x-CC α
    linear_combination (x+CC α)*J*(squareRate.map (Int.castRingHom ℂ))*hi -
      (x+CC α)*inv
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i

end GammaMeasure.EllipticModel
