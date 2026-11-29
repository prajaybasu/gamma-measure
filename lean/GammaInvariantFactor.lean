module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic

/-! A common factor of a squarefree polynomial and its leaf derivative
produces a primitive in the coefficient field. -/

@[expose] public section
namespace GammaMeasure
open Polynomial
open scoped Differential

section
variable {K : Type*} [CommRing K] [Differential K]

/-- Implicit differentiation with constant vertical velocity v. -/
noncomputable abbrev leafDeriv (v : K) := Differential.implicitDeriv (C v)

theorem leafDeriv_coeff (v : K) (p : Polynomial K) (i : ℕ) :
    (leafDeriv v p).coeff i = (p.coeff i)′ + v * (p.coeff (i + 1) * (i + 1 : ℕ)) := by
  simp [leafDeriv, Differential.implicitDeriv, Polynomial.coeff_derivative]

theorem leafDeriv_map {B : Type*} [CommRing B] [Differential B] [Algebra K B]
    [DifferentialAlgebra K B] (v : K) (p : Polynomial K) :
    (leafDeriv v p).map (algebraMap K B) =
      leafDeriv (algebraMap K B v) (p.map (algebraMap K B)) := by
  ext i
  simp [leafDeriv_coeff, deriv_algebraMap]

end

variable {K : Type*} [Field K] [Differential K]

theorem leafDeriv_natDegree_le (v : K) (p : Polynomial K) :
    (leafDeriv v p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]

theorem leafDeriv_degree_lt (v : K) {p : Polynomial K} (hp : p.Monic) :
    (leafDeriv v p).degree < p.natDegree := by
  apply (Polynomial.degree_lt_iff_coeff_zero ..).mpr
  intro i hi
  rw [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]
  rcases eq_or_lt_of_le hi with rfl | h
  · simp [coeff_natDegree, hp.leadingCoeff]
  · simp [coeff_eq_zero_of_natDegree_lt h]

variable [CharZero K]

/-- The next-to-leading coefficient of a monic invariant polynomial
gives an explicit primitive, even if the original polynomial splits. -/
theorem primitive_of_invariant (v : K) {p : Polynomial K}
    (hp : p.Monic) (hn : 0 < p.natDegree) (hd : p ∣ leafDeriv v p) :
    ∃ c : K, c′ = v := by
  have dz : leafDeriv v p = 0 := by
    by_contra h
    have bound := Polynomial.natDegree_le_of_dvd hd h
    have lt := leafDeriv_degree_lt v hp
    rw [Polynomial.degree_eq_natDegree h, Nat.cast_lt] at lt
    omega
  have coef := congrArg (fun f : Polynomial K ↦ f.coeff (p.natDegree - 1)) dz
  rw [leafDeriv_coeff, Nat.sub_add_cancel hn, coeff_natDegree, hp.leadingCoeff,
    Polynomial.coeff_zero, one_mul] at coef
  refine ⟨-p.coeff (p.natDegree - 1) / (p.natDegree : K), ?_⟩
  rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _), map_neg, smul_eq_mul]
  have nz : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  linear_combination -coef

/-- The squarefree condition is taken after extending the coefficient field. -/
theorem coprime_leafDeriv (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) : IsCoprime f (leafDeriv v f) := by
  classical
  apply isRelPrime_iff_isCoprime.mp
  intro d hd hD
  by_contra hunit
  obtain ⟨p, hp, hirr, hpd⟩ := exists_monic_irreducible_factor d hunit
  have hits := hpd.trans hD
  obtain ⟨g, rfl⟩ := hpd.trans hd
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hits
  have hprod := (dvd_add_right (dvd_mul_right p _)).mp hits
  have hnot : ¬ p ∣ g := fun h ↦ hirr.not_isUnit (sf p (mul_dvd_mul_left p h))
  have inv : p ∣ leafDeriv v p := (hirr.prime.dvd_mul.mp hprod).resolve_left hnot
  exact noPrimitive (primitive_of_invariant v hp hirr.natDegree_pos inv)

/-- The nonzero resultant with the common degree padding used in the elliptic contact bound. -/
theorem leaf_resultant_ne (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) (hf : f ≠ 0) :
    f.resultant (leafDeriv v f) f.natDegree f.natDegree ≠ 0 := by
  have bound := leafDeriv_natDegree_le v f
  let g := leafDeriv v f
  have h := resultant_add_right_deg f g f.natDegree g.natDegree
    (f.natDegree - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le bound, coeff_natDegree] at h
  rw [show f.resultant (leafDeriv v f) f.natDegree f.natDegree = _ from h]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero _ _ (coprime_leafDeriv v noPrimitive f sf))

end GammaMeasure
