module
public import GammaMeasure
public import GammaTorsionValues
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The two scalar endpoints. The simultaneous-separation premise is explicit;
all four final numerical conversion inequalities are discharged inside Lean. -/
@[expose] public noncomputable section
open Real Polynomial
namespace GammaMeasure

def quarterXi : ℝ := sqrt (2*π) / Real.Gamma (1/4)
def thirdXi : ℝ := sqrt 3 * π / Real.Gamma (1/3)^2

/-- The chord between 1 and 3/2 gives the upper bounds. The chord from
1+s to 2 gives the lower bound at s=1/4 or 1/3 by evaluating at 3/2. -/
private theorem gamma_chord {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.Gamma (a*u+b*v) ≤ a*Real.Gamma u+b*Real.Gamma v :=
  Real.convexOn_Gamma.2 hu hv ha hb hab

private theorem gamma_half_bounds :
    7/8 < Real.Gamma (3/2) ∧ Real.Gamma (3/2) < 1 := by
  refine ⟨?_,Real.Gamma_three_div_two_lt_one⟩
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  nlinarith [Real.pi_gt_d2,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg Real.pi]

theorem quarter_inputs :
    (0 ≤ quarterXi ∧ quarterXi ≤ 1) ∧ |Real.Gamma (1/4)| < 4 := by
  have h := gamma_half_bounds
  have hu := gamma_chord (u:=1) (v:=3/2) (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := gamma_chord (u:=1/4+1) (v:=2) (a:=2/3) (b:=1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.Gamma_one,Real.Gamma_two] at hu hl
  rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hu hl
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)
  refine ⟨⟨by unfold quarterXi; positivity, (div_le_one hp).mpr ?_⟩,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨hp.le,by nlinarith [Real.pi_lt_four]⟩
  · rw [abs_of_pos hp]; linarith

theorem third_inputs :
    (0 ≤ thirdXi ∧ thirdXi ≤ 1) ∧ |Real.Gamma (1/3)| < 4 := by
  have h := gamma_half_bounds
  have hu := gamma_chord (u:=1) (v:=3/2) (a:=1/3) (b:=2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := gamma_chord (u:=1/3+1) (v:=2) (a:=3/4) (b:=1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.Gamma_one,Real.Gamma_two] at hu hl
  rw [show (4/3:ℝ)=1/3+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hu hl
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)
  refine ⟨⟨by unfold thirdXi; positivity, (div_le_one (sq_pos_of_pos hp)).mpr ?_⟩,?_⟩
  · have h₃ : sqrt 3 ≤ 7/4 := (Real.sqrt_le_iff).mpr (by norm_num)
    have hπ : π ≤ 22/7 := by linarith [Real.pi_lt_d4]
    have hG : 5/2 ≤ Real.Gamma (1/3) := by linarith [h.1]
    nlinarith [mul_le_mul h₃ hπ Real.pi_pos.le (by norm_num),
      sq_nonneg (Real.Gamma (1/3)-5/2)]
  · rw [abs_of_pos hp]; linarith [h.2]

theorem quarter_chart :
    quarterXi^3 * Real.Gamma (1/4) = π/CM.varpi ∧
    2*quarterXi^4 = π/CM.varpi^2 := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)).ne'
  have hs := sq_sqrt (by positivity : 0 ≤ 2*π)
  unfold quarterXi CM.varpi LSG.LemniscateIndep.varpi
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind

theorem third_chart :
    2*thirdXi^2*Real.Gamma (1/3)/3 = π/CM.omegaRho ∧
    8*thirdXi^3/9 = 2*π/(sqrt 3*CM.omegaRho^2) := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)).ne'
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold thirdXi CM.omegaRho
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind

/-- Díaz's root inequality, specialized to s=3 and real input. -/
def DiazAt (x : ℝ) : Prop :=
  ∀ Q : Polynomial ℤ, Irreducible Q → 0 < Q.natDegree →
      |Q.eval₂ (Int.castRingHom ℝ) x| ≤ 1 → ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧
      ‖(x:ℂ)-z‖^6 ≤ |Q.eval₂ (Int.castRingHom ℝ) x|^3*(2:ℝ)^(3*Q.natDegree)*
        (Q.natDegree:ℝ)^((Q.natDegree:ℝ)/2)*
        Real.exp (Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure)*Q.natDegree)

/-- The required consequence of simultaneous separation for a root and a rational. -/
def RootSeparation (D : ℕ) (square : Bool) (x y v m h K c : ℝ) : Prop :=
  ∀ (Q : Polynomial ℤ) (z : ℂ), Irreducible Q → 0 < Q.natDegree → Q.natDegree ≤ D →
    Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ m*h → Q.eval₂ (Int.castRingHom ℂ) z = 0 →
    Real.exp (-(K*Q.natDegree*(h+10)+c*K*Real.log ((Q.map (Int.castRingHom ℂ)).mahlerMeasure))) ≤
      chartDistance square z x v y

private theorem conversion_log (x : ℝ) (hx : 0 < x) (h : x ≤ 2 ^ 40) : log x ≤ 40 := by
  have h₁ := Real.log_le_log hx h
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h₁ h₂
  linarith

theorem concrete_conversion (D : ℕ) (K U c m J x y v h : ℝ) (square : Bool)
    (hD : 1 ≤ D) (hm : 10 ^ 9 ≤ m) (hd : (D : ℝ) + 1 ≤ 2 ^ 40) (hH : 1000000 ≤ h)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hU : K ≤ U)
    (height : 10 * K + 100 ≤ (U - K) * 1000000)
    (acc : J < 208 / 625 * D * m) (hJ : J = U * D + c * K * m + 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : |y| ≤ 4)
    (diaz : DiazAt x) (separate : RootSeparation D square x y v m h K c) :
    exp (-J*h) < |v-y| := by
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have dge : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hlog := conversion_log _ (by positivity : (0:ℝ)<D+1) hd
  have hlog' := conversion_log _ dpos ((by linarith : (D:ℝ)≤D+1).trans hd)
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
  have mh : (10:ℝ)^15 ≤ m*h := by
    calc (10:ℝ)^15 = 10^9*1000000 := by norm_num
         _ ≤ _ := mul_le_mul hm hH (by norm_num) (by linarith)
  rw [hJ,neg_mul]
  apply separation_to_approximation D square x y v m h (999/1000) (208/625) U K c hy hD hx hx'
    (by linarith) (by linarith) (by norm_num) hK hc (hK.trans hU) _ _ (hJ ▸ acc) _ diaz separate
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity)]
    have hq : log ((D:ℝ)+1)/D ≤ 40 := (div_le_iff₀ dpos).mpr (by linarith)
    linarith
  · have hbud := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hU)
    linarith
  · have hquot : (log 2 + log D/6)/(m*h) < 1/10000000 := by
      rw [div_lt_iff₀ (show 0 < m * h by linarith)]
      linarith
    linarith

theorem quarter_effective_of_separation (v h : ℝ) (hh : 1000000 ≤ h)
    (diaz : DiazAt quarterXi)
    (sep : RootSeparation 51798194527 true quarterXi (Real.Gamma (1 / 4)) v 40719172165 h
        3269750364 4) :
    exp (-(701934971139715373915:ℝ)*h) < |v-Real.Gamma (1/4)| := by
  apply concrete_conversion 51798194527 3269750364 3269783062 4 40719172165 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
        quarter_inputs.2.le diaz sep

theorem third_effective_of_separation (v h : ℝ) (hh : 1000000 ≤ h)
    (diaz : DiazAt thirdXi)
    (sep : RootSeparation 30285331547 false thirdXi (Real.Gamma (1 / 3)) v 31660276516 h
        2547390562 3) :
    exp (-(319102607999910413669:ℝ)*h) < |v-Real.Gamma (1/3)| := by
  apply concrete_conversion 30285331547 2547390562 2547416036 3 31660276516 _ _ _ _ _ false
    (by decide) (by norm_num) (by norm_num) hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) third_inputs.1.1 third_inputs.1.2
        third_inputs.2.le diaz sep

/-- The effective heights used by the rational-approximation estimates. -/
def rationalLogHeight (a : ℤ) (q : ℕ) : ℝ := log (max |(a:ℝ)| (q:ℝ))

def RationalRootSeparation (D : ℕ) (square : Bool) (x y m K c : ℝ) : Prop :=
  ∀ (a : ℤ) (q : ℕ), a.natAbs.Coprime q → 0 < q → 1000000 ≤ rationalLogHeight a q →
    RootSeparation D square x y ((a:ℝ)/q) m (rationalLogHeight a q) K c

theorem quarter_exponent_of_separation (diaz : DiazAt quarterXi)
    (sep : RationalRootSeparation 51798194527 true quarterXi (Real.Gamma (1 / 4))
      40719172165 3269750364 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((701934971139715373915:ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀:=1000000) quarter_inputs.2 (by norm_num) _ ε hε
  intro a q hred hq hh
  rw [abs_sub_comm]
  exact quarter_effective_of_separation _ _ hh diaz (sep a q hred hq hh)

theorem third_exponent_of_separation (diaz : DiazAt thirdXi)
    (sep : RationalRootSeparation 30285331547 false thirdXi (Real.Gamma (1 / 3))
      31660276516 2547390562 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((319102607999910413669:ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  apply eventual_exponent (H₀:=1000000) third_inputs.2 (by norm_num) _ ε hε
  intro a q hred hq hh
  rw [abs_sub_comm]
  exact third_effective_of_separation _ _ hh diaz (sep a q hred hq hh)

end GammaMeasure
