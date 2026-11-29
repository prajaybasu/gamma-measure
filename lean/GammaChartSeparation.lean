module
public import GammaCellSeparation
public import GammaThetaGrowth
public import GammaSigmaOrbit
import all GammaDiskShape
import all GammaChartHeight

/-! The classical chart inputs and separation for a single disk with proved margins. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real Complex Filter NumberField LSG.Weierstrass
open scoped Topology

/-- Optional classical theta-identity interface for each lattice (superseded by
`chart_sigma_global` in `GammaSigmaOrbit`, which proves the sigma growth bound
directly from the canonical product). The period is the full real period. -/
structure DiskThetaInput (hex : Bool) where
  ratio : ℂ
  den : ℂ
  im_eq : ratio.im = latticeSpacing hex
  identity : ∀ z : ℂ, sigma (chartPeriods hex) z =
    (chartOmega hex/(Real.pi:ℂ))*Complex.exp (((Real.pi/(2*ratio.im*(chartOmega hex)^2):ℝ):ℂ)*z^2)*
      (∑' n : ℤ, jacobiTerm ratio ((Real.pi:ℂ)*z/chartOmega hex) n)/den
  jacobi : Tendsto (fun N : ℕ => (2*Real.exp (-Real.pi*ratio.im/4))*
    ∏ k ∈ Finset.range N, ‖1-(Complex.exp (2*Complex.I*(Real.pi:ℂ)*ratio))^(k+1)‖^3)
    atTop (𝓝 ‖den‖)

/-- Identify the angular derivative tested by the two-lattice interval check. -/
theorem chart_theta_norm (hex : Bool) :
    ‖chartTheta hex‖ = Real.pi/(latticeSpacing hex*(chartOmega hex)^2) := by
  cases hex
  · simp [chartTheta,latticeSpacing,chartOmega,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos CM.varpi_pos,abs_of_pos Real.pi_pos]
  · have h := CM.omegaRho_pos
    have h3 : 0<Real.sqrt 3 := by positivity
    simp [chartTheta,CM.etaRho,CM.r3,chartOmega,latticeSpacing,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,abs_of_pos h3,abs_of_pos Real.pi_pos]
    ring

theorem DiskThetaInput.period {hex : Bool} (_data : DiskThetaInput hex) :
    2 ≤ chartOmega hex := (chart_period_bounds hex).1

theorem DiskThetaInput.periodUpper {hex : Bool} (_data : DiskThetaInput hex) :
    6 * chartOmega hex / Real.pi < 8 := (chart_period_bounds hex).2

theorem chart_theta_le_two (hex : Bool) :
    ‖chartTheta hex‖ ≤ 2 := by
  have hp := (chart_period_bounds hex).1
  rw [chart_theta_norm, div_le_iff₀ (mul_pos (spacing_pos hex) (sq_pos_of_pos (by linarith)))]
  have h := mul_le_mul (spacing_bounds hex).1
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 2) (by norm_num) (spacing_pos hex).le
  nlinarith [Real.pi_lt_four]

theorem DiskThetaInput.numer {hex : Bool} (data : DiskThetaInput hex) :
    2 / (1 - Real.exp (-Real.pi * data.ratio.im)) < 3 := by
  rw [data.im_eq]
  exact (theta_product_scalars (spacing_bounds hex).1 (spacing_bounds hex).2).1

theorem DiskThetaInput.denom {hex : Bool} (data : DiskThetaInput hex) :
    1 / 2 < 2 * Real.exp (-Real.pi * data.ratio.im / 4) *
      (1 - 3 * Real.exp (-2 * Real.pi * data.ratio.im) /
        (1 - Real.exp (-2 * Real.pi * data.ratio.im))) := by
  rw [data.im_eq]
  exact (theta_product_scalars (spacing_bounds hex).1 (spacing_bounds hex).2).2

theorem DiskThetaInput.sigma_on_disk {hex : Bool} (data : DiskThetaInput hex)
    (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R + 1) :
    ‖sigma (chartPeriods hex) z‖ ≤ Real.exp (DiskCell.logSigma hex R) := by
  have ωpos : 0<chartOmega hex := by linarith [data.period]
  have hp : 0<data.ratio.im := data.im_eq ▸ spacing_pos hex
  have bound := sigma_growth_from_theta _ _ _ _ ωpos hp data.identity data.jacobi data.numer
    data.denom data.periodUpper z
  apply bound.trans
  rw [DiskCell.logSigma,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8),data.im_eq]
  gcongr
  rw [div_mul_eq_mul_div]
  have sp := spacing_pos hex
  gcongr

theorem physical_chart_pair (hex : Bool) :
    let square := !hex
    let x := if hex then thirdXi else quarterXi
    let y := if hex then Real.Gamma (1/3) else Real.Gamma (1/4)
    chartPair square (x:ℂ) (y:ℂ) = ![chartBeta hex,chartTheta hex] := by
  cases hex
  · have eq₁ := congrArg Complex.ofReal quarter_chart.1
    have eq₂ := congrArg Complex.ofReal quarter_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simpa [chartPair,chartTheta] using eq₂
  · have eq₁ := congrArg Complex.ofReal third_chart.1
    have eq₂ := congrArg Complex.ofReal third_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
        at eq₂
      change 8*(thirdXi:ℂ)^3/9 = CM.etaRho/(CM.omegaRho:ℂ)
      rw [eq₂]; unfold CM.etaRho CM.r3
      ring_nf

theorem separation_of_cell_margins_direct (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex)
    (rs : ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    DiskRowSeparation c.degreeTriple (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
          := by
  intro F nf p H degree Hmin height
  rw [physical_chart_pair hex]
  let φ : F →+* ℂ := F.subtype
  let Δ := max ‖chartBeta hex-φ (p 0)‖ ‖chartTheta hex-φ (p 1)‖
  change Real.exp (-(c.slope:ℝ)*H) ≤ max ‖φ (p 0)-chartBeta hex‖ ‖φ (p 1)-chartTheta hex‖
  rw [norm_sub_rev (φ (p 0)),norm_sub_rev (φ (p 1))]
  change _ ≤ Δ
  have hpos : 0<chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have βnorm : ‖chartBeta hex‖ = Real.pi/chartOmega hex := by
    simp [chartBeta,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hpos]
  have half : 1/2 ≤ ‖chartBeta hex‖ := by
    rw [βnorm,le_div_iff₀ hpos]
    have h := (div_lt_iff₀ Real.pi_pos).mp (chart_period_bounds hex).2
    linarith
  have beta : ‖chartBeta hex‖≤3 := by
    rw [βnorm,div_le_iff₀ hpos]; linarith [Real.pi_lt_four,(chart_period_bounds hex).1]
  by_cases close : Δ < 1/2
  · have dx : ‖chartBeta hex-φ (p 0)‖≤Δ := le_max_left ..
    have dy : ‖chartTheta hex-φ (p 1)‖≤Δ := le_max_right ..
    have nz : p 0 ≠ 0 := by
      intro e
      rw [e,map_zero,sub_zero] at dx
      linarith
    have triangle (v u : ℂ) : ‖v‖ ≤ ‖u‖+‖u-v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
    have near : ∀ j, ‖φ (p j)‖≤4 := by
      intro j; fin_cases j
      · change ‖φ (p 0)‖≤4
        exact (triangle (φ (p 0)) (chartBeta hex)).trans (by linarith [dx])
      · change ‖φ (p 1)‖≤4
        exact (triangle (φ (p 1)) (chartTheta hex)).trans
          (by linarith [dy, chart_theta_le_two hex])
    obtain ⟨sign,sgn⟩ : ∃ sign : Bool, CM.equianharmonic.derivWeierstrassP CM.hexNode =
        (if sign then (1:ℂ) else -1)*Complex.I := by
      rcases CM.hex_torsion.2 with h|h
      · exact ⟨true,by simpa using h⟩
      · exact ⟨false,by simpa using h⟩
    apply (chart_separation_at_height c hex sign ok margins φ p nz H Δ Hmin height
      (by exact_mod_cast degree) rs (chart_period_bounds hex).1 (fun _ => sgn) near
      (by linarith) (chart_theta_le_two hex) dx dy
      (chart_sigma_on_disk hex)).le
  · have cs : 0<c.slope := by
      simp [DiskCell.valid] at ok
      grind
    have scale : 1≤(c.slope:ℝ)*H := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast cs) (by linarith)
    have up := Real.add_one_le_exp ((c.slope:ℝ)*H)
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    apply le_trans _ (le_of_not_gt close)
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

abbrev PrimeEstimate := ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n

theorem separation_of_cell_margins (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex) (_data : DiskThetaInput hex)
    (rs : ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    DiskRowSeparation c.degreeTriple (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
          :=
  separation_of_cell_margins_direct hex c ok margins rs

end GammaMeasure
