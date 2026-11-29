module
public import GammaAnalyticRows
public import GammaTorsionJets

/-! Normalized Taylor series of the actual elliptic functions in the displacement coordinate. -/
@[expose] public noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries Finset
open scoped Topology
namespace GammaMeasure

def analyticJet (f : ℂ → ℂ) (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f z / (n.factorial : ℂ)

@[simp] theorem coeff_analyticJet (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    coeff n (analyticJet f z) = iteratedDeriv n f z / (n.factorial : ℂ) := coeff_mk _ _

theorem analyticJet_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    analyticJet f z = analyticJet g z := by
  ext n
  rw [coeff_analyticJet,coeff_analyticJet,h.iteratedDeriv_eq n]

theorem analyticJet_deriv (f : ℂ → ℂ) (z : ℂ) :
    derivative (analyticJet f z) = analyticJet (deriv f) z := by
  ext n
  simp only [coeff_derivative,coeff_analyticJet,Nat.factorial_succ,Nat.cast_mul,
    iteratedDeriv_succ']
  field_simp ; push_cast ; ring

theorem analyticJet_mul {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) : analyticJet (f*g) z = analyticJet f z * analyticJet g z := by
  ext n
  simp only [coeff_analyticJet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem analyticJet_const_mul (f : ℂ → ℂ) (c z : ℂ) :
    analyticJet (fun w => c*f w) z = C c * analyticJet f z := by
  ext n
  simp only [coeff_C_mul,coeff_analyticJet,iteratedDeriv_const_mul_field]
  ring

theorem analyticJet_add {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    analyticJet (f+g) z = analyticJet f z + analyticJet g z := by
  ext n
  simp [coeff_analyticJet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

@[simp] theorem analyticJet_const (c z : ℂ) : analyticJet (fun _ => c) z = C c := by
  ext n
  cases n <;> simp [coeff_analyticJet,iteratedDeriv_succ']

theorem actual_hex_displacement (s : ℂ) (hs : s ∈ CM.equianharmonic.lattice) (t : ℕ) :
    let z := CM.hexNode+s
    let V := analyticJet CM.equianharmonic.weierstrassP z
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  let L := CM.equianharmonic
  let z := CM.hexNode+s
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  apply hex_parameter_mass
  · simp [CM.equianharmonic.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      ]
    change ‖deriv L.weierstrassP (CM.hexNode+s)‖ ≤ 1
    rw [L.deriv_weierstrassP,L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]
  · rw [analyticJet_deriv,analyticJet_deriv,L.deriv_weierstrassP]
    have eqn : deriv L.derivWeierstrassP =ᶠ[𝓝 z] fun w =>
      6 * ((L.weierstrassP*L.weierstrassP) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [(hasDerivAt_derivWeierstrassP L hw).deriv,CM.hex_invariants.1]
      simp [sq]
    rw [analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_mul (L.analyticOnNhd_weierstrassP z hz) (L.analyticOnNhd_weierstrassP z hz),sq]

/-- On the square lattice H = ℘−1 and V = ℘′/(4i) are the displacements
whose coefficient masses enter the arithmetic height comparison. -/
theorem actual_square_displacement (s : ℂ) (hs : s ∈ CM.lemniscatic.lattice) (t : ℕ) :
    let z := CM.lemniscatic.ω₁/2+s
    let H := analyticJet (fun w => CM.lemniscatic.weierstrassP w-1) z
    let V := analyticJet (fun w => -I/4 * CM.lemniscatic.derivWeierstrassP w) z
    jetMass 16 t H ≤ 1/8 ∧ jetMass 16 t V ≤ 1/8 := by
  let L := CM.lemniscatic
  let z := L.ω₁/2+s
  let x := L.weierstrassP
  let y := L.derivWeierstrassP
  let h : ℂ → ℂ := fun w => x w-1
  let v : ℂ → ℂ := fun w => -I/4*y w
  have hz : z ∉ L.lattice := fun H => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem H hs)
  have hx : x z = 1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : y z = 0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.2
  have hh : AnalyticAt ℂ h z := (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  change jetMass 16 t (analyticJet h z) ≤ 1/8 ∧ jetMass 16 t (analyticJet v z) ≤ 1/8
  apply square_parameter_mass
  · simp [h,hx]
  · simp [v,hy]
  · rw [analyticJet_deriv,← analyticJet_const_mul]
    apply analyticJet_congr
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [((hasDerivAt_weierstrassP L hw).sub_const 1).deriv]
    unfold v y
    linear_combination (L.derivWeierstrassP w)*I_sq
  · have eqn : deriv v =ᶠ[𝓝 z] fun w => -I *
        (((fun _ : ℂ => (1:ℂ)) + (fun w => 3*h w) + (fun w => (3/2:ℂ)*(h*h) w)) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [((hasDerivAt_derivWeierstrassP L hw).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp [h,x]
      ring
    have h₀ : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z := analyticAt_const
    have h₁ : AnalyticAt ℂ (fun w => 3*h w) z := analyticAt_const.mul hh
    have h₂ : AnalyticAt ℂ (fun w => (3/2:ℂ)*(h*h) w) z := analyticAt_const.mul (hh.mul hh)
    rw [analyticJet_deriv,analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_add (h₀.add h₁) h₂,analyticJet_add h₀ h₁,analyticJet_const,
      analyticJet_const_mul,analyticJet_const_mul,analyticJet_mul hh hh,sq]

end GammaMeasure
