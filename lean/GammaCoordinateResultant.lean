module
public import GammaLeafResultant
public import GammaEllipticContact
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The resultant in the coordinate ring of y²=x³−g₂x/4−g₃/4.
Substitution of the analytic elliptic functions transports this very
determinant to the one in the differential ring of periodic functions. -/
@[expose] public noncomputable section
namespace GammaMeasure
namespace EllipticModel
open Polynomial Periodic LSG.Weierstrass
open scoped Differential
variable (L : PeriodPair)

def model : WeierstrassCurve.Affine ℂ := ⟨0,0,0,-L.g₂/4,-L.g₃/4⟩
abbrev R := (model L).CoordinateRing
abbrev coord : Polynomial ℂ →+* R L := AdjoinRoot.of _
def ordinate : R L := AdjoinRoot.root (model L).polynomial

def analyticY : Periodic.Ring L := diff L (wp L) * constants L (1/2)
theorem wp_val (z : ℂ) (hz : z ∉ L.lattice) : ev L z (wp L) = L.weierstrassP z :=
  ofRegular_apply L _ _ _ _ hz

theorem analyticY_val (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (analyticY L) = L.derivWeierstrassP z * (1/2) := by
  rw [analyticY,map_mul]
  congr 1
  have := (hasDerivAt_ev L (wp L) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (wp_val L w hw).symm))
  exact this.unique (hasDerivAt_weierstrassP L hz)

@[simp] theorem horizontal_val (p : Polynomial ℂ) (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (horizontal L p) = p.eval (L.weierstrassP z) := by
  change ev L z (p.eval₂ (constants L) (wp L)) = _
  rw [hom_eval₂,wp_val L z hz]
  rfl

theorem analyticY_equation : (model L).polynomial.eval₂ (horizontal L) (analyticY L) = 0 := by
  apply ext_regular L
  intro z hz
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,
    eval₂_C,map_sub,map_add,map_pow,map_mul,map_zero,horizontal_val _ _ _ hz,analyticY_val _ _ hz,
    eval_X,eval_C,model]
  simp only [eval₂_zero,map_zero] at *
  linear_combination (L.derivWeierstrassP_sq z hz)/4

def uniformize : R L →+* Periodic.Ring L :=
  AdjoinRoot.lift (horizontal L) (analyticY L) (analyticY_equation L)

theorem uniformize_coord (p : Polynomial ℂ) : uniformize L (coord L p) = horizontal L p :=
  AdjoinRoot.lift_of (analyticY_equation L)
theorem uniformize_ordinate : uniformize L (ordinate L) = analyticY L :=
  AdjoinRoot.lift_root (analyticY_equation L)

theorem diff_horizontal (p : Polynomial ℂ) :
    diff L (horizontal L p) = 2 * analyticY L * horizontal L p.derivative := by
  apply ext_regular L
  intro z hz
  have h₁ := (hasDerivAt_ev L (horizontal L p) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (horizontal_val L p w hw).symm))
  have h₂ := (p.hasDerivAt (L.weierstrassP z)).comp z (hasDerivAt_weierstrassP L hz)
  rw [h₁.unique h₂,map_mul,map_mul,map_ofNat,analyticY_val L z hz,horizontal_val L _ z hz]
  ring

def derivativeCoeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) : R L :=
  2 * ordinate L * coord L (Q.coeff i).derivative +
    coord L (-X-C α) * (coord L (Q.coeff (i+1)) * (i+1 : ℕ))

def leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) : Polynomial (R L) :=
  ∑ i ∈ Finset.range (Q.natDegree+1), monomial i (derivativeCoeff L Q α i)

theorem leaf_coeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) :
    (leaf L Q α).coeff i = derivativeCoeff L Q α i := by
  classical
  simp only [leaf,finsetSum_coeff,coeff_monomial_apply,Finset.sum_ite_eq',Finset.mem_range]
  by_cases hi : i < Q.natDegree + 1
  · simp [hi]
  · have hz := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)
    have hz' := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i+1 by omega)
    simp [hi,derivativeCoeff,hz,hz']

theorem uniformize_leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) :
    (leaf L Q α).map (uniformize L) = leafDeriv (slope L α) (Q.map (horizontal L)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp only [coeff_map,leaf_coeff,leafDeriv_coeff,derivativeCoeff,map_add,map_mul,map_natCast,
    map_ofNat,uniformize_coord,uniformize_ordinate]
  change _ = diff L (horizontal L _) + _
  rw [diff_horizontal]
  simp [Periodic.slope,horizontal]

theorem coordinate_resultant_ne (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (coord L)).resultant (leaf L Q α) Q.natDegree Q.natDegree ≠ 0 := by
  intro h
  have H := congrArg (uniformize L) h
  have id : (uniformize L).comp (coord L) = horizontal L := RingHom.ext (uniformize_coord L)
  rw [← resultant_map_map,Polynomial.map_map,id,uniformize_leaf,map_zero] at H
  exact elliptic_leaf_resultant L α Q irr hb H
theorem primitive_fibre_ne (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q)
    (hb : Q.natDegree ≠ 0) (x : ℂ) : Q.map (evalRingHom x) ≠ 0 := by
  intro h
  apply not_isUnit_X_sub_C x ((irr.isPrimitive hb) (X-C x) _)
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  have := congrArg (fun q : Polynomial ℂ => q.coeff i) h
  simpa [Polynomial.IsRoot] using this

/-- The two coefficient estimates are computed on the same Weierstrass model. -/
theorem coord_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a) (coord L p) := by
  have eqn : coord L p = p • (1 : R L) + (0 : Polynomial ℂ) • ordinate L := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero, two_nsmul, WithBot.bot_add, WithBot.add_bot, max_bot_right, two_mul,
      Nat.cast_add]
  exact add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)

theorem ordinate_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a+3) (coord L p * ordinate L) := by
  have eqn : coord L p * ordinate L = (0 : Polynomial ℂ) • (1 : R L) + p • ordinate L := by
    rw [zero_smul,zero_add,Algebra.smul_def]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero,two_nsmul,WithBot.bot_add,max_bot_left,two_mul,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)) le_rfl

theorem leaf_pole (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (a i : ℕ)
    (ha : ∀ j, (Q.coeff j).natDegree ≤ a) :
    poleBound (model L) (2*a+2) ((leaf L Q α).coeff i) := by
  rw [leaf_coeff,derivativeCoeff]
  apply pole_add
  · let p := Q.coeff i
    by_cases hp : p.natDegree = 0
    · have hconst := eq_C_of_natDegree_eq_zero hp
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [hconst,derivative_C,map_zero,mul_zero]
      exact pole_zero _ _
    · have hp' : p.derivative.natDegree ≤ a-1 := (natDegree_derivative_le p).trans
          (Nat.sub_le_sub_right (ha i) 1)
      have hb : ((2:Polynomial ℂ)*p.derivative).natDegree ≤ a-1 := by
        apply natDegree_mul_le.trans
        simpa using hp'
      have h := ordinate_pole L _ _ hb
      have hdeg : 2*(a-1)+3 ≤ 2*a+2 := by have := ha i; change p.natDegree ≤ a at this; omega
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [show 2*ordinate L*coord L p.derivative =
          coord L ((2:Polynomial ℂ)*p.derivative)*ordinate L by rw [map_mul,map_ofNat]; ring]
      exact h.trans (by exact_mod_cast hdeg)
  · let b : Polynomial ℂ := -X-C α
    have hb : b.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hi : ((i+1 : ℕ) : Polynomial ℂ).natDegree ≤ 0 := by simp
    have hd := (natDegree_mul_le (p := b) (q := (Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))).trans
      (add_le_add hb ((natDegree_mul_le.trans (add_le_add (ha _) hi))))
    have bound := coord_pole L (b*((Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))) (a+1) (by omega)
    simpa [b,map_mul, Nat.mul_add] using bound

end EllipticModel
end GammaMeasure
