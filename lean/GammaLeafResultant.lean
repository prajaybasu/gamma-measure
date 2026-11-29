module

public import GammaPeriodicField
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Nonvanishing of the leaf resultant for bivariate polynomials on the
Weierstrass uniformization, in either orientation and at every complex slope. -/

@[expose] public section
noncomputable section
namespace GammaMeasure.Periodic
open Polynomial LSG.Weierstrass
open scoped Differential

variable (L : PeriodPair)

def constants : ℂ →+* Ring L where
  toFun a := ⟨fun _ ↦ a, analyticOnNhd_const, by simp, by simp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def wp : Ring L := ofRegular L L.weierstrassP
  L.analyticOnNhd_weierstrassP
  (fun ω hω z _ ↦ L.weierstrassP_add_coe z ⟨ω,hω⟩)

def horizontal : Polynomial ℂ →+* Ring L := eval₂RingHom (constants L) (wp L)

theorem horizontal_injective : Function.Injective (horizontal L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply p.eq_zero_of_infinite_isRoot
  apply (infinite_image_weierstrassP L).mono
  rintro _ ⟨z, hz, rfl⟩
  have h := congrArg (ev L z) hp
  change ev L z (p.eval₂ (constants L) (wp L)) = ev L z 0 at h
  rw [hom_eval₂, map_zero] at h
  change p.eval₂ (RingHom.id ℂ) (ev L z (wp L)) = 0 at h
  have hw : ev L z (wp L) = L.weierstrassP z := ofRegular_apply L _ _ _ z hz
  simpa [Polynomial.IsRoot, hw] using h

abbrev CoeffField := FractionRing (Ring L)

instance : CharZero (Ring L) := RingHom.charZero (ev L 0)

local instance : Differential (CoeffField L) := fractionDifferential (Ring L) (CoeffField L)
local instance : DifferentialAlgebra (Ring L) (CoeffField L) :=
  fractionDifferential_compatible (Ring L) (CoeffField L)

def slope (α : ℂ) : Ring L := -wp L - constants L α

theorem slope_no_primitive (α : ℂ) :
    ¬ ∃ c : CoeffField L, c′ = algebraMap _ _ (slope L α) := by
  apply elliptic_fraction_no_primitive L α (slope L α) (ev L) (hasDerivAt_ev L)
    (fun a ↦ a.property.2.1)
  · intro b hb
    by_contra! h
    exact hb (ext_regular L h)
  · intro z hz
    simp only [slope, map_sub, map_neg]
    change -(ev L z (wp L)) - α = _
    rw [show ev L z (wp L) = L.weierstrassP z from ofRegular_apply L _ _ _ z hz]

/-- An injective horizontal coordinate preserves separability after any
extension to a coefficient field of characteristic zero. -/
theorem squarefree_horizontal_map {K : Type*} [Field K] [CharZero K]
    (ρ : Polynomial ℂ →+* K) (inj : Function.Injective ρ)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    Squarefree (Q.map ρ) := by
  let F := FractionRing (Polynomial ℂ)
  let j : F →+* K := IsFractionRing.lift inj
  have hj : j.comp (algebraMap _ F) = ρ := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  have ir := ((irr.isPrimitive hb).irreducible_iff_irreducible_map_fraction_map (K := F)).mp irr
  have sep := ir.separable.map (f := j)
  rw [Polynomial.map_map, hj] at sep
  exact sep.squarefree

theorem resultant_over_domain {A K : Type*} [CommRing A] [Field K] [CharZero K]
    [Algebra A K] [Differential A] [Differential K] [DifferentialAlgebra A K]
    (hι : Function.Injective (algebraMap A K))
    (x : Polynomial ℂ →+* A) (hx : Function.Injective x)
    (v : A) (hv : ¬ ∃ c : K, c′ = algebraMap A K v)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map x).resultant (leafDeriv v (Q.map x)) Q.natDegree Q.natDegree ≠ 0 := by
  let ρ := (algebraMap A K).comp x
  have inj : Function.Injective ρ := hι.comp hx
  have nd := Polynomial.natDegree_map_eq_of_injective (p := Q) inj
  have nz : Q.map ρ ≠ 0 := by
    intro h
    exact hb (by simpa [h] using nd.symm)
  have h := leaf_resultant_ne _ hv _ (squarefree_horizontal_map ρ inj Q irr hb) nz
  rw [nd] at h
  intro bad
  apply h
  have hm := congrArg (algebraMap A K) bad
  rw [← Polynomial.resultant_map_map, leafDeriv_map, Polynomial.map_map, map_zero] at hm
  exact hm

/-- For each irreducible factor of positive vertical degree the leaf
resultant is nonzero, with both degrees padded to the original vertical degree. -/
theorem elliptic_leaf_resultant (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (horizontal L)).resultant (leafDeriv (slope L α) (Q.map (horizontal L)))
      Q.natDegree Q.natDegree ≠ 0 :=
  resultant_over_domain (K := CoeffField L) (IsFractionRing.injective _ _)
    (horizontal L) (horizontal_injective L) (slope L α) (slope_no_primitive L α) Q irr hb

end GammaMeasure.Periodic
