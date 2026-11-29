module
public import GammaScalarArithmetic
public import GammaUniformGeometry

/-! The four fixed scalar margins for the square and hexagonal lattices.
    All rational enclosures in this file are checked by the kernel. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Scalar Real

def angle (hex outer : Bool) (ratio : Value) :=
  match hex, outer with
  | false, false => arcsine ratio 1.120215250 1.120215262
  | false, true => arcsine ratio 1.118350542 1.118350555
  | true, false => arcsine ratio 0.893953347 0.893953360
  | true, true => arcsine ratio 0.893426356 0.893426369

def areaMoment (hex outer : Bool) (radius height : Value) : Value × Value :=
  let u := angle hex outer (height/radius)
  let s := sine (2*u)
  (radius^(2:ℕ) * (2*u+s), radius^(4:ℕ) * (u+s/3-sine (4*u)/12))

def spacing (hex : Bool) : Value := if hex then root 3 / 2 else 1
def epsilon : Value := 1 / 48
def tMax (hex : Bool) : Value := if hex then 212133 else 264576

def geometry (hex : Bool) : Value × Value × Value :=
  let v := spacing hex
  let offset := if hex then v/3 else 0
  let pad := root (1+v^(2:ℕ))/2
  let ri := 20+(1/2-pad)*epsilon
  let ro := 20+(51/100+pad)*epsilon
  let ai := (areaMoment hex false ri (18*v)).1
  let outer := areaMoment hex true ro (18*v+(v/2+offset)*epsilon)
  (ai/v, outer.1/v, root (outer.2/ai))

theorem geometry_spec (hex : Bool) :
    (geometry hex).1.val = clipArea (innerClip hex) (innerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.1.val = clipArea (outerClip hex) (outerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.2.val = sqrt (clipMoment (outerClip hex) (outerHeight hex) /
      clipArea (innerClip hex) (innerHeight hex)) := by
  have ang (outer : Bool) (x : Value) : (angle hex outer x).val = arcsin x.val := by
    cases hex <;> cases outer <;> rfl
  have sn (x : Value) : (sine x).val = sin x.val := by rfl
  have sq (x : Value) : (root x).val = sqrt x.val := by rfl
  cases hex <;>
    norm_num [geometry, areaMoment, spacing, epsilon, clipArea, clipMoment, innerClip,
      outerClip, innerHeight, outerHeight, padding, rowOffset, latticeSpacing, ang, sn, sq,
      div_eq_mul_inv]

/-- Lower bound for normalized interpolation gain, upper bound for normalized Hermite cost. -/
def interpolation (hex : Bool) (nodes : Value × Value × Value) : Value × Value :=
  let v := spacing hex
  let e := epsilon
  let e2 := e^(2:ℕ)
  let N0 := nodes.1
  let N1 := nodes.2.1
  let rms := nodes.2.2
  let n0 := N0-e2
  let centroid := if hex then root 3 * e / 3 else 0
  let i1 := 20+3*e/2
  let R := 20+e/2
  let V (r : Value) := r^(2:ℕ) + 2*r*centroid + rms^(2:ℕ)
  let vs : Value := 1/320
  let gain := N0*(logarithm (80/root (V i1)) - vs*centroid -
    vs^(2:ℕ)*rms^(2:ℕ)/(2*(1-vs*R)))
  let c := piBox/v
  let X (r : Value) :=
    let per := logarithm ((1+e2/n0)*c*V r/n0)/2 + 1/2 - logarithm (9/10)
    N1*maximum per 0 + e2*(900+logarithm (6*(r+R)*tMax hex))
  let invs := (N1/8+400*e2)/2 + (N1/64+400*e2)/4
  (gain, maximum (X i1) (X (4*i1)-gain) + invs)

/-- Fixed analytic envelopes at the degree caps. The scale ranges from 48 to `tMax hex`. -/
def scalarMargins (hex : Bool) : Value × Value :=
  let e := epsilon
  let e2 := e^(2:ℕ)
  let H : Value := 1000000
  let t := tMax hex
  let x0 := H*8*48
  let x1 := H*8*t
  let a := (18/10)/54+1/x0
  let z := 4*a*54+3*54/x0+1/x0
  let b := 54*(36+e)
  let bmax := b*t
  let K := (36+e)*t+4
  let lx := if hex then 0 else logarithm (5/4)
  let rho := logarithm 4+a*lx+b*logarithm (4*K)/(8*H)
  let col := a*lx+b/8+b*logarithm (3*K)/(8*H)
  let ell := logarithm 4+rat (103883/100000)*(1+logarithm bmax)
  let q : Value := 5/4
  let cost := (1+q)*col+(z+q)*ell+q*rho*e2 +
    (1+q)*(1+e2)*logarithm ((a*x1+1)*(bmax+1))/(2*x0) + logarithm 3*e2/x0
  let sigma (r : Value) := logarithm 8*e2 + piBox*(r+e/2)^(2:ℕ)/(2*spacing hex)
  let i1 := 20+3*e/2
  let coeff := 2*a+b/(8*H)
  let growth := coeff*sigma (4*i1)+a*logarithm 3*e2 +
    b/(8*H)*logarithm (1+12*4*i1*t)*e2
  let common := coeff*sigma i1+a*lx*e2+(logarithm (8/7)+logarithm bmax)*e2/x0 +
    b*logarithm (4*K)/(8*H)*e2
  let geom := geometry hex
  let gg := interpolation hex geom
  let err := maximum (gg.2+(logarithm (2*geom.2.1*t^(2:ℕ)*x1*x1)/x0+logarithm 64)*e2)
    (z*logarithm 64*e2) + common
  (gg.1-cost-growth,(if hex then 16100 else 15200) - (8+e/H)*(cost+err))

/-- Read off a strict real lower bound from a successful rational computation. -/
theorem lower_of_check (a : Value) (r : ℚ) (h : a.ok && decide (r < a.lo)) : (r:ℝ) < a.val := by
  obtain ⟨ok,lower⟩ := Bool.and_eq_true_iff.mp h
  exact (by exact_mod_cast of_decide_eq_true lower : (r:ℝ) < a.lo).trans_le (a.sound ok).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
-- The kernel reduces rational Taylor series for every logarithm and angle in this margin.
theorem square_scalar_contraction : (15.87:ℝ) < (scalarMargins false).1.val := by
  exact_mod_cast lower_of_check (scalarMargins false).1 15.87 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
-- The kernel reduces rational Taylor series for every logarithm and angle in this margin.
theorem square_scalar_separation : (78.64:ℝ) < (scalarMargins false).2.val := by
  exact_mod_cast lower_of_check (scalarMargins false).2 78.64 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
-- The kernel reduces rational Taylor series for every logarithm and angle in this margin.
theorem hex_scalar_contraction : (5.51:ℝ) < (scalarMargins true).1.val := by
  exact_mod_cast lower_of_check (scalarMargins true).1 5.51 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
-- The kernel reduces rational Taylor series for every logarithm and angle in this margin.
theorem hex_scalar_separation : (99.99:ℝ) < (scalarMargins true).2.val := by
  exact_mod_cast lower_of_check (scalarMargins true).2 99.99 (by decide +kernel)

end GammaMeasure.UniformLaw
