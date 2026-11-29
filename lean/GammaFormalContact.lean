module
public import GammaCoordinateResultant
public import GammaTorsionJets

/-! The Bézout contact estimate in any uniformizing parameter on the two cubics. -/
@[expose] public noncomputable section
namespace GammaMeasure.EllipticModel
open Polynomial
open scoped Differential
variable (L : PeriodPair)
abbrev Series := PowerSeries ℂ
abbrev CC := PowerSeries.C (R := ℂ)

def formalChart (x y : Series)
    (curve : y ^ 2 = x ^ 3 + CC (-L.g₂ / 4) * x + CC (-L.g₃ / 4)) : R L →ₐ[ℂ] Series :=
  AdjoinRoot.liftAlgHom (S := ℂ) (model L).polynomial (aeval x) y (by
    simp [model,WeierstrassCurve.Affine.polynomial,curve]
    ; simp [eval₂_pow,eval₂_C] )

private abbrev rateDifferential (r : Series) : Differential Series := by
  let : Algebra ℤ Series := Ring.toIntAlgebra Series
  exact ⟨Derivation.mk' (((r • PowerSeries.derivative (R := ℂ)).toAddMonoidHom).toIntLinearMap)
      (fun a b => (r • PowerSeries.derivative (R := ℂ)).leibniz a b)⟩

theorem chain_at_chart (φ : R L →ₐ[ℂ] Series) (x y r Z : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative x * r = 2 * y)
    (zd : PowerSeries.derivative Z * r = -x - CC α)
    (Q : Polynomial (Polynomial ℂ)) :
    ((leaf L Q α).map φ.toRingHom).eval Z =
      PowerSeries.derivative (((Q.map (coord L)).map φ.toRingHom).eval Z) * r := by
  let : Differential Series := rateDifferential r
  let p := (Q.map (coord L)).map φ.toRingHom
  have rate (s : Series) : s′ = PowerSeries.derivative s * r := by
    change r * PowerSeries.derivative s = _
    ring
  have Z' : Z′ = -x - CC α := (rate Z).trans zd
  have id (a : Polynomial ℂ) : (aeval x a)′ = (2*y) * aeval x a.derivative := by
    rw [rate,Derivation.comp_aeval_eq]
    change aeval x a.derivative * PowerSeries.derivative x * r = _
    rw [mul_assoc,xd,mul_comm]
  have eqn : (leaf L Q α).map φ.toRingHom = leafDeriv (-x-CC α) p := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    simp only [coeff_map,leaf_coeff,derivativeCoeff,map_add,map_mul,map_natCast,map_ofNat,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe,hx,hy,leafDeriv_coeff,p,id]
    simp
  rw [eqn,← rate]
  exact (Differential.deriv_aeval_eq_implicitDeriv Z (C (-x-CC α)) (by simpa using Z') p).symm

theorem contact_at_chart (φ : R L →ₐ[ℂ] Series) (x y r : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative x * r = 2 * y) (u : R L) (hu : φ u = PowerSeries.X)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ i, (Q.coeff i).natDegree ≤ a)
    (Z : Fin M → Series) (e : Fin M → ℕ)
    (distinct : Function.Injective fun i => PowerSeries.constantCoeff (Z i))
    (zd : ∀ i, PowerSeries.derivative (Z i) * r = -x - CC α)
    (hit : ∀ i, PowerSeries.X ^ (e i) ∣ (((Q.map (coord L)).map φ.toRingHom).eval (Z i))) :
    ∑ i, e i ≤ 4*a*Q.natDegree+2*Q.natDegree+min M Q.natDegree := by
  apply elliptic_factor_contact (model L) φ u hu _ (leaf L Q α) a Q.natDegree M
    natDegree_map_le _ (fun i => by rw [coeff_map]; exact coord_pole L _ _ (ha i))
    (leaf_pole L Q α a · ha) (coordinate_resultant_ne L α Q irr hb) Z e (fun _ => r) distinct _ hit
    (fun i => chain_at_chart L φ x y r (Z i) α hx hy xd (zd i) Q)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [leaf_coeff,derivativeCoeff,Q.coeff_eq_zero_of_natDegree_lt hn,
      Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n+1 by omega)]
  · have ident : (PowerSeries.constantCoeff (R := ℂ)).comp (φ.toRingHom.comp (coord L)) =
        evalRingHom (PowerSeries.constantCoeff x) := by
      ext a
      · simp [hx]
      · simp [hx]
    rw [Polynomial.map_map,Polynomial.map_map]
    change Q.map (PowerSeries.constantCoeff.comp (φ.toRingHom.comp (coord L))) ≠ 0
    rw [ident]
    exact primitive_fibre_ne Q irr hb _

end GammaMeasure.EllipticModel
