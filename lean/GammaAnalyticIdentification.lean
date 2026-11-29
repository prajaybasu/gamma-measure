module
public import GammaAnalyticTaylor

/-! Compare the normalized analytic derivatives of the zeta leaf with its arithmetic chart. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped Topology

theorem analyticJet_pow {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    analyticJet (f^n) z = analyticJet f z ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; change analyticJet (fun _ => (1:ℂ)) z = 1
    rw [analyticJet_const,map_one]
  | succ n ih => rw [pow_succ,pow_succ,analyticJet_mul (hf.pow n) hf,ih]

theorem analytic_vertical_derivative (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice) :
    derivative (analyticJet (fun w => (zeta L w-θ*w)/I) z) =
      C I * (C θ + analyticJet L.weierstrassP z) := by
  rw [analyticJet_deriv]
  have h : deriv (fun w => (zeta L w-θ*w)/I) =ᶠ[𝓝 z]
      fun w => I * (((fun _ : ℂ => θ) + L.weierstrassP) w) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    have eqd : HasDerivAt (fun v => (zeta L v-θ*v)/I) ((-L.weierstrassP w-θ*1)/I) w :=
      (((hasDerivAt_zeta L hw).sub ((hasDerivAt_id' w).const_mul θ)).div_const I)
    rw [eqd.deriv]
    simp only [Pi.add_apply,mul_one]
    field_simp
    linear_combination -(θ+L.weierstrassP w)*I_sq
  rw [analyticJet_congr h,analyticJet_const_mul,
    analyticJet_add analyticAt_const (L.analyticOnNhd_weierstrassP z hz),analyticJet_const]

private theorem hex_curve_jet {z : ℂ} (hz : z ∉ CM.equianharmonic.lattice) :
    let V := analyticJet CM.equianharmonic.weierstrassP z
    (derivative V)^2 = 4*V^3-1 := by
  let L := CM.equianharmonic
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have h : (L.derivWeierstrassP^2) =ᶠ[𝓝 z] fun w =>
      ((fun w => (4:ℂ)*(L.weierstrassP^3) w) + (fun _ : ℂ => (-1:ℂ))) w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    simpa [CM.hex_invariants.1,CM.hex_invariants.2,L,sub_eq_add_neg] using
        L.derivWeierstrassP_sq w hw
  change (derivative (analyticJet L.weierstrassP z))^2 = _
  have h4 : AnalyticAt ℂ (fun w => (4:ℂ)*(L.weierstrassP^3) w) z := analyticAt_const.mul (hx.pow 3)
  rw [analyticJet_deriv,L.deriv_weierstrassP,← analyticJet_pow hy,analyticJet_congr h,
    analyticJet_add h4 (analyticAt_const (v:=(-1:ℂ))),analyticJet_const_mul,
    analyticJet_pow hx,analyticJet_const,map_ofNat,map_neg,map_one]
  ring

private theorem hex_chain_factor (V : ℂ⟦X⟧) (ε : ℂ) (hε : ε ^ 2 = 1)
    (hV : constantCoeff V = 0) (hW : constantCoeff (derivative V) = ε * I)
    (curve : (derivative V) ^ 2 = 4 * V ^ 3 - 1) :
    subst V (hexKernel ℂ) * derivative V = C (ε*I) := by
  let φ := substAlgHom (R:=ℂ) (HasSubst.of_constantCoeff_zero' hV)
  have H := congrArg φ (hex_kernel_square (K:=ℂ))
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat] at H
  have x : φ X = V := by dsimp only [φ]; rw [coe_substAlgHom,subst_X
      (HasSubst.of_constantCoeff_zero' hV)]
  rw [x] at H
  simp only [φ,coe_substAlgHom] at H
  have hi : (C (ε*I) : ℂ⟦X⟧)^2 = -1 := by rw [← map_pow,mul_pow,hε,I_sq,one_mul,map_neg,map_one]
  have e : (subst V (hexKernel ℂ)*derivative V)^2=(C (ε*I))^2 := by
    rw [mul_pow,curve,hi]; linear_combination -H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  · have c := congrArg constantCoeff h
    rw [map_mul,hW,show constantCoeff (subst V (hexKernel ℂ)) = constantCoeff (hexKernel ℂ) from
        constantCoeff_subst_of_constantCoeff_zero hV _,
      map_neg,constantCoeff_C] at c
    have : (hexKernel ℂ).constantCoeff=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; norm_num [hexKernel,hexKernelCoeff]
    rw [this,one_mul] at c
    exfalso
    have : ε*I=0 := by linear_combination c/2
    rcases mul_eq_zero.mp this with h|h
    · simp [h] at hε
    · exact I_ne_zero h

theorem hex_actual_vertical (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1) :
    let L := CM.equianharmonic
    let z := CM.hexNode+((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [V,z,L.weierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,CM.hex_torsion.1,L]
  have hw : constantCoeff (derivative V)=ε*I := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,analyticJet_deriv,L.deriv_weierstrassP,z,L.derivWeierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,hsign,L]
  have h := HasSubst.of_constantCoeff_zero' hv
  apply series_eq_of_derivative
  · rw [analytic_vertical_derivative L θ z hz,derivative_subst h,hex_primitive_ode]
    change C I*(C θ+V) = subst V (C ε*(C θ+X)*hexKernel ℂ)*derivative V
    rw [← coe_substAlgHom (R:=ℂ) h]
    have hc (u : ℂ) : (substAlgHom (R:=ℂ) h) (C u) = C u := (substAlgHom h).commutes u
    rw [map_mul,map_mul,map_add,hc,hc,show (substAlgHom (R:=ℂ) h) X = V by
      rw [coe_substAlgHom,subst_X h]]
    rw [coe_substAlgHom,mul_assoc,hex_chain_factor V ε hε hv hw (hex_curve_jet hz)]
    rw [show C (ε*I) = C ε*C I from map_mul _ _ _]
    have he := congrArg (PowerSeries.C (R:=ℂ)) hε
    rw [map_pow,map_one] at he
    linear_combination -(C I*(C θ+V))*he
  · have cs : constantCoeff (subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ)) =
        constantCoeff (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,hexVertical,hexLinear] using CM.hex_row_value m n

private theorem square_curve_jet {z : ℂ} (hz : z ∉ CM.lemniscatic.lattice) :
    let L := CM.lemniscatic
    let x := analyticJet L.weierstrassP z
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    4*V^2=x-x^3 ∧ 2*derivative V= -C I*(3*x^2-1) := by
  intro L x V
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have he : (L.derivWeierstrassP^2) =ᶠ[𝓝 z]
      (fun u => (4:ℂ)*(L.weierstrassP^3) u) + (fun u => (-4:ℂ)*L.weierstrassP u) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    simpa [L,CM.square_invariants.1,CM.square_invariants.2,sub_eq_add_neg] using
        L.derivWeierstrassP_sq u hu
  have h4 : AnalyticAt ℂ (fun u => (4:ℂ)*(L.weierstrassP^3) u) z := analyticAt_const.mul (hx.pow 3)
  have hn : AnalyticAt ℂ (fun u => (-4:ℂ)*L.weierstrassP u) z := analyticAt_const.mul hx
  have hc : C (-I/4)^2 = (C (-1/16):ℂ⟦X⟧) := by
    rw [← map_pow]; congr 1; linear_combination I_sq / 16
  constructor
  · dsimp only [V,x]; rw [analyticJet_const_mul,mul_pow,hc,← analyticJet_pow
      hy,analyticJet_congr he,
      analyticJet_add h4 hn,analyticJet_const_mul,analyticJet_const_mul,analyticJet_pow hx]
    have h16 : (C (-1/16:ℂ) : ℂ⟦X⟧) * 16 = -1 := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 16,← map_mul]; norm_num
    simp only [map_neg,map_ofNat]
    linear_combination ((analyticJet L.weierstrassP z)^3-analyticJet L.weierstrassP z)*h16
  · have hd : deriv (fun u => -I/4 * L.derivWeierstrassP u) =ᶠ[𝓝 z]
        fun u => (-I/4)*(((fun u => (6:ℂ)*(L.weierstrassP^2) u) + fun _ : ℂ => (-2:ℂ)) u) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      rw [((hasDerivAt_derivWeierstrassP L hu).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp; ring
    have h6 : AnalyticAt ℂ (fun u => (6:ℂ)*(L.weierstrassP^2) u) z :=
      analyticAt_const.mul (hx.pow 2)
    dsimp only [V,x]; rw [analyticJet_deriv,analyticJet_congr hd,analyticJet_const_mul,
      analyticJet_add h6 (analyticAt_const (v:=(-2:ℂ))),analyticJet_const_mul,analyticJet_pow
          hx,analyticJet_const]
    have hI : C (-I/4) * 4 = (-C I : ℂ⟦X⟧) := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 4,← map_mul,← map_neg]; congr 1; ring
    simp only [map_neg,map_ofNat]
    linear_combination (3*x^2-1)*hI

private theorem square_substitute (V x : ℂ⟦X⟧) (hV : constantCoeff V = 0)
    (hx : constantCoeff x = 1) (hc : 4 * V ^ 2 = x - x ^ 3)
    (hd : 2 * derivative V = -C I * (3 * x ^ 2 - 1)) :
    subst V (squareHorizontal.map (Int.castRingHom ℂ))=x ∧
    subst V (squareRate.map (Int.castRingHom ℂ))*derivative V= -C I := by
  let h := HasSubst.of_constantCoeff_zero' hV
  let φ := (substAlgHom (R:=ℂ) h).toRingHom.comp (PowerSeries.map (Int.castRingHom ℂ))
  have app (v : ℤ⟦X⟧) : φ v = subst V (v.map (Int.castRingHom ℂ)) := by
    simp only [φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,coe_substAlgHom]
  let T := φ squareBranch
  have h₀ : constantCoeff T=0 := by
    rw [show T = _ from app squareBranch,
      show constantCoeff (subst V (squareBranch.map (Int.castRingHom ℂ))) =
        constantCoeff (squareBranch.map (Int.castRingHom ℂ)) from
            constantCoeff_subst_of_constantCoeff_zero hV _,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          square_branch_origin, map_zero]
  have hX : φ X = V := by rw [app,map_X,subst_X h]
  have cubic := congrArg φ square_branch_cubic
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,hX] at cubic
  change T*(1-T)*(1-2*T)=V^2 at cubic
  let y := 1-2*T
  have key : (x-y)*(x^2+x*y+y^2-1)=0 := by dsimp only [y]; linear_combination hc + 4*cubic
  have nz : x^2+x*y+y^2-1 ≠ 0 := by
    intro he
    have contra := congrArg (constantCoeff (R:=ℂ)) he
    norm_num [y,hx,h₀] at contra
  have xy := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right nz)
  have jac := congrArg φ square_rate_inverse
  simp only [squareJacobian,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow] at jac
  rw [← app,← app,xy]
  constructor
  · simp only [y,T,squareHorizontal,map_sub,map_mul,map_one,map_ofNat]
  · rw [xy] at hd
    change (1-6*T+6*T^2)*φ squareRate=1 at jac
    dsimp only [y] at hd
    apply mul_left_cancel₀ (show (2:ℂ⟦X⟧)≠0 by
      intro eq
      have bad := congrArg (constantCoeff (R:=ℂ)) eq
      simp only [map_ofNat,map_zero] at bad
      norm_num at bad)
    linear_combination (φ squareRate)*hd - 2*C I*jac

theorem square_actual_vertical (m n : ℤ) :
    let L := CM.lemniscatic
    let z := L.ω₁/2 + ((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4*L.derivWeierstrassP u) z
    analyticJet L.weierstrassP z = subst V (squareHorizontal.map (Int.castRingHom ℂ)) ∧
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.2,L]
  have hx : constantCoeff (analyticJet L.weierstrassP z)=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [z,L.weierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.1,L]
  obtain ⟨sq,der⟩ := square_curve_jet hz
  obtain ⟨hor,jac⟩ := square_substitute V _ hv hx sq der
  refine ⟨hor.symm,series_eq_of_derivative ?_ ?_⟩
  · have h := HasSubst.of_constantCoeff_zero' hv
    rw [analytic_vertical_derivative L θ z hz,derivative_subst h,square_primitive_ode,
      ← coe_substAlgHom (R:=ℂ) h,map_neg,map_mul,map_add,
      show (substAlgHom (R:=ℂ) h) (C θ)=C θ from (substAlgHom h).commutes θ]
    simp only [coe_substAlgHom,hor,neg_mul,mul_assoc,jac]
    ring
  · have cs : constantCoeff (subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ)) =
        constantCoeff (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,squareVertical] using CM.square_row_value m n

/-- Each analytic monomial column is the lower-triangular transform of the
arithmetic coefficients, with the same transform for every monomial. -/
theorem entire_monomial_jet (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    coeff t (analyticJet (entireMonomial L θ a b i j) z) =
      ∑ l ∈ Finset.range (t+1), coeff t (S*V^l) * coeff l (x^i*Z^j) := by
  intro S
  let f : ℂ → ℂ := fun w => (zeta L w-θ*w)/I
  have hs := (differentiable_sigma L).analyticAt z
  have hp := L.analyticOnNhd_weierstrassP z hz
  have hf : AnalyticAt ℂ f z := by
    have hζ := (differentiableOn_zeta L).analyticAt ((isOpen_compl_lattice L).mem_nhds hz)
    exact (hζ.sub (analyticAt_const.mul analyticAt_id)).div analyticAt_const I_ne_zero
  have eqn : entireMonomial L θ a b i j =ᶠ[𝓝 z] (sigma L)^(2*a+b)*L.weierstrassP^i*f^j := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    exact entireMonomial_eq L θ hi hj hw
  have hc : constantCoeff V=0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have h := HasSubst.of_constantCoeff_zero' hc
  rw [analyticJet_congr eqn,analyticJet_mul ((hs.pow _).mul (hp.pow _)) (hf.pow _),
    analyticJet_mul (hs.pow _) (hp.pow _),analyticJet_pow hs,analyticJet_pow hp,analyticJet_pow
        hf,hx]
  change coeff t (S*subst V x^i*analyticJet (fun w => (zeta L w-θ*w)/I) z^j) = _
  rw [hZ,mul_assoc,← scaled_jet_subst S V _ hv,← coe_substAlgHom (R:=ℂ) h,
    map_mul (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h)]

end GammaMeasure
