module
public import GammaAnalyticIdentification
public import GammaShiftedSigma

/-! Normalized derivatives of the entire interpolation vector at actual lattice nodes.
The outer sigma bound supplies the sole analytic size premise on the node disk. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries Finset

theorem analytic_node_error (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (W R δ B : ℝ)
    (node : ‖z‖ + 1 ≤ R) (hW : 0 ≤ W) (hd : 0 ≤ δ) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖ ≤ W)
    (mass : ∀ k, jetMass 16 (k+1) V ≤ 1/8) (raw : ℕ → ℂ)
    (error : ∀ l ≤ t, ‖coeff l (x^i*Z^j)-raw l‖ ≤ 4^l*B*δ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*raw l‖ ≤ (8/7)*64^t*W^(2*a+b)*B*δ := by
  intro S
  have hs := (differentiable_sigma L).analyticAt z
  have hPow : ∀ n, ‖coeff n S‖ ≤ 16^n*W^(2*a+b) := by
    apply hex_sigma_taylor (f:=(sigma L)^(2*a+b)) (by positivity) ((differentiable_sigma L).pow
        _).diffContOnCl node
    · intro w hw; simpa using pow_le_pow_left₀ (norm_nonneg _) (bound w hw) (2*a+b)
    · intro n; rw [← coeff_analyticJet,analyticJet_pow hs]
  have jets := entire_monomial_jet L θ z hz V x Z hv hx hZ hi hj t
  change coeff t _ = ∑ l ∈ range (t+1), coeff t (S*V^l)*coeff l (x^i*Z^j) at jets
  rw [jets,← sum_sub_distrib]
  simp only [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ (by positivity) hB hd _ error
  intro l _
  exact scaled_power_coeff S V _ (by positivity) hPow mass l t

theorem hex_node_error (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.equianharmonic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := CM.hexNode+shift
    let β := (Real.pi:ℂ)/CM.omegaRho
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)+1/3|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*hexRawJet n ε A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*(b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.weierstrassP_add_coe CM.hexNode
      ⟨shift,hs⟩,CM.hex_torsion.1,L]
  have hnorm : ‖ε‖≤1 := by
    have := congrArg norm hε
    rw [norm_pow,norm_one] at this
    nlinarith [norm_nonneg ε]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)+1/3|).trans nr
  apply analytic_node_error L θ z hz V X (hexVertical n ε β θ) hv _ (hex_actual_vertical m n ε
      hsign hε)
    hi hj t W R δ _ node hW ((norm_nonneg _).trans dx) (by positivity) bound
    (actual_hex_displacement shift hs)
  · intro l hl
    exact (hex_raw_error n ε β θ A₁ A₂ M δ hnorm hβ hθ h₁ h₂ dx dy nr i j b l hj).trans_eq (by ring)
  · rw [subst_X (HasSubst.of_constantCoeff_zero' (show constantCoeff V=0 by
      rwa [← coeff_zero_eq_constantCoeff_apply]))]

theorem square_node_error (m n : ℤ) {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.lemniscatic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := L.ω₁/2+shift
    let β := (Real.pi:ℂ)/LSG.LemniscateIndep.varpi
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*squareRawJet n A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*((5/4)^a*b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2)
      ⟨shift,hs⟩,CM.square_torsion.2,L]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)|).trans nr
  obtain ⟨hx,hZ⟩ := square_actual_vertical m n
  apply analytic_node_error L θ z hz V _ _ hv hx hZ hi hj t W R δ _ node hW
    ((norm_nonneg _).trans dx) (by positivity) bound (fun k =>
      (actual_square_displacement shift hs (k+1)).2)
  intro l hl
  exact square_raw_error n β θ A₁ A₂ M δ hβ hθ h₁ h₂ dx dy nr i j a b l hi hj

end GammaMeasure
