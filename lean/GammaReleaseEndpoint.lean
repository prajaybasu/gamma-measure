module
public import GammaReplayGeometry
public import GammaThetaGrowth
public import GammaChartScalars
import all GammaDiskCells
import all GammaChartHeight

/-! Irrationality-measure endpoints conditional on named classical inputs
and the fixed numerical cells replayed by the independent interval verifier. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Real Complex Filter NumberField LSG.Weierstrass
open scoped Topology

/-- The classical theta identities for each lattice
needed for uniform sigma growth. The period is the full real period. -/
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

theorem DiskThetaInput.theta {hex : Bool} (_data : DiskThetaInput hex) :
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

theorem separation_of_cell_margins (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex) (data : DiskThetaInput hex)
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
  have hpos : 0<chartOmega hex := by linarith [data.period]
  have βnorm : ‖chartBeta hex‖ = Real.pi/chartOmega hex := by
    simp [chartBeta,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hpos]
  have half : 1/2 ≤ ‖chartBeta hex‖ := by
    rw [βnorm,le_div_iff₀ hpos]
    have h := (div_lt_iff₀ Real.pi_pos).mp data.periodUpper
    linarith
  have beta : ‖chartBeta hex‖≤3 := by
    rw [βnorm,div_le_iff₀ hpos]; linarith [Real.pi_lt_four,data.period]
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
        exact (triangle (φ (p 1)) (chartTheta hex)).trans (by linarith [dy,data.theta])
    obtain ⟨sign,sgn⟩ : ∃ sign : Bool, CM.equianharmonic.derivWeierstrassP CM.hexNode =
        (if sign then (1:ℂ) else -1)*Complex.I := by
      rcases CM.hex_torsion.2 with h|h
      · exact ⟨true,by simpa using h⟩
      · exact ⟨false,by simpa using h⟩
    apply (chart_separation_at_height c hex sign ok margins φ p nz H Δ Hmin height
      (by exact_mod_cast degree) rs data.period (fun _ => sgn) near (by linarith) data.theta dx dy
      data.sigma_on_disk).le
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

theorem quarter_rows_of_replay (data : DiskThetaInput false) (rs : PrimeEstimate)
    (replay : ∀ c ∈ quarterDiskCells, c.Replay false) :
    ∀ r ∈ quarterDegreeRows, DiskRowSeparation r true quarterXi (Real.Gamma (1/4)) := by
  rw [← quarter_cell_projection]
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have valid := List.all_eq_true.mp disk_cell_shapes.2.2.1 c hc
  apply separation_of_cell_margins false c valid _ data rs
  apply (replay c hc).margins data.period valid <;> simp [DiskCell.valid] at valid <;> grind

theorem third_rows_of_replay (data : DiskThetaInput true) (rs : PrimeEstimate)
    (replay : ∀ c ∈ thirdDiskCells, c.Replay true) :
    ∀ r ∈ thirdDegreeRows, DiskRowSeparation r false thirdXi (Real.Gamma (1/3)) := by
  rw [← third_cell_projection]
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have valid := List.all_eq_true.mp disk_cell_shapes.2.2.2 c hc
  apply separation_of_cell_margins true c valid _ data rs
  apply (replay c hc).margins data.period valid <;> simp [DiskCell.valid] at valid <;> grind

theorem quarter_release_exponent (data : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (replay : ∀ c ∈ quarterDiskCells, c.Replay false)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((701934971139715373915:ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent_from_disk_rows diaz (quarter_rows_of_replay data primes replay) ε hε

theorem third_release_exponent (data : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (replay : ∀ c ∈ thirdDiskCells, c.Replay true)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((319102607999910413669:ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent_from_disk_rows diaz (third_rows_of_replay data primes replay) ε hε

theorem quarter_release_effective (data : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (replay : ∀ c ∈ quarterDiskCells, c.Replay false)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (red : a.natAbs.Coprime q)
    (high : 1000000 ≤ rationalLogHeight a q) :
    Real.exp (-(701934971139715373915:ℝ)*rationalLogHeight a q) < |Real.Gamma (1/4)-(a:ℝ)/q| := by
  rw [abs_sub_comm]
  apply quarter_effective_of_separation _ _ high diaz
  exact separation_from_period_pair _ true _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows quarterDegreeRows true _ _ quarter_degree_cover
      (quarter_rows_of_replay data primes replay)) a q red hq high

theorem third_release_effective (data : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (replay : ∀ c ∈ thirdDiskCells, c.Replay true)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (red : a.natAbs.Coprime q)
    (high : 1000000 ≤ rationalLogHeight a q) :
    Real.exp (-(319102607999910413669:ℝ)*rationalLogHeight a q) < |Real.Gamma (1/3)-(a:ℝ)/q| := by
  rw [abs_sub_comm]
  apply third_effective_of_separation _ _ high diaz
  exact separation_from_period_pair _ false _ _ _ _ (by norm_num) root_height_comparison
    (period_pair_from_rows thirdDegreeRows false _ _ third_degree_cover
      (third_rows_of_replay data primes replay)) a q red hq high
end GammaMeasure
