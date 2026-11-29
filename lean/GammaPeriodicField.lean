module

public import GammaFractionLeaf
public import GammaExtendDeriv

/-! The field of quotients of doubly periodic holomorphic functions away
from a period lattice, equipped with differentiation in the complex plane. -/

@[expose] public section
noncomputable section
namespace GammaMeasure
open scoped Topology Differential
open Set Filter LSG.Weierstrass

namespace Periodic
variable (L : PeriodPair)

/-- Values on the lattice are filled with the value at a single regular
point. This realizes functions on the punctured plane as a pointwise ring. -/
def Ring : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ ∧
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) ∧
    (∀ z ∈ L.lattice, f z = f (L.ω₁ / 2))}
  zero_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩
  one_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun ω h z hz ↦ congrArg₂ (· + ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· + ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩
  neg_mem' := fun hf ↦ ⟨hf.1.neg, fun ω h z hz ↦ congrArg Neg.neg (hf.2.1 ω h z hz),
    fun z hz ↦ congrArg Neg.neg (hf.2.2 z hz)⟩
  mul_mem' := fun hf hg ↦ ⟨hf.1.mul hg.1, fun ω h z hz ↦ congrArg₂ (· * ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· * ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩

def ev (z : ℂ) : Ring L →+* ℂ := (Pi.evalRingHom _ z).comp (Ring L).subtype

theorem ext_regular {a b : Ring L} (h : ∀ z ∉ L.lattice, ev L z a = ev L z b) : a = b := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ L.lattice
  · rw [a.property.2.2 z hz, b.property.2.2 z hz]
    exact h _ L.ω₁_div_two_notMem_lattice
  · exact h z hz

instance : NoZeroDivisors (Ring L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have zero : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, a.val z * b.val z = 0 :=
      fun z _ ↦ congrArg (ev L z) hab
    rcases a.property.1.eq_zero_or_eq_zero_of_mul_eq_zero b.property.1 zero
      (isConnected_compl_lattice L).isPreconnected with h | h
    · exact Or.inl (ext_regular L h)
    · exact Or.inr (ext_regular L h)

instance : IsDomain (Ring L) := NoZeroDivisors.to_isDomain _

/-- Extend a regular periodic function to the chosen pointwise model. -/
def ofRegular (f : ℂ → ℂ) (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ)
    (hp : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) : Ring L := by
  classical
  let g := fun z ↦ if z ∈ L.lattice then f (L.ω₁ / 2) else f z
  refine ⟨g, fun z hz ↦ (ha z hz).congr ?_, ?_, ?_⟩
  · filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
    simp [g, show w ∉ L.lattice from hw]
  · intro ω hω z hz
    simpa [g, hz, add_notMem_lattice L hz hω] using hp ω hω z hz
  · intro z hz
    simp [g, hz]

@[simp] theorem ofRegular_apply (f ha hp z) (hz : z ∉ L.lattice) :
    ev L z (ofRegular L f ha hp) = f z := by
  classical
  change (if z ∈ L.lattice then _ else _) = _
  simp [hz]

def diff (a : Ring L) : Ring L := ofRegular L (deriv a.val)
  (fun z hz ↦ (a.property.1 z hz).deriv) (by
    intro ω hω z hz
    have same : (fun w ↦ a.val (w + ω)) =ᶠ[𝓝 z] a.val := by
      filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
      exact a.property.2.1 ω hω w hw
    have hd := (a.property.1 _ (add_notMem_lattice L hz hω)).differentiableAt.hasDerivAt
    have hc := hd.comp z ((hasDerivAt_id z).add_const ω)
    simpa using ((hc.congr_of_eventuallyEq same.symm).deriv.symm))

theorem hasDerivAt_ev (a : Ring L) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ ev L w a) (ev L z (diff L a)) z := by
  classical
  change HasDerivAt a.val (if z ∈ L.lattice then _ else deriv a.val z) z
  rw [ite_eq_right hz]
  exact (a.property.1 z hz).differentiableAt.hasDerivAt

instance : Differential (Ring L) where
  deriv := Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := diff L
        map_zero' := by
          apply ext_regular L
          intro z hz
          exact (hasDerivAt_ev L 0 z hz).unique (hasDerivAt_const z 0)
        map_add' := by
          intro a b
          apply ext_regular L
          intro z hz
          rw [map_add]
          exact (hasDerivAt_ev L (a + b) z hz).unique ((hasDerivAt_ev L a z hz).add
            (hasDerivAt_ev L b z hz)) })
    (by
      intro a b
      apply ext_regular L
      intro z hz
      change ev L z (diff L (a * b)) = _
      simp only [smul_eq_mul, map_add, map_mul]
      have h := (hasDerivAt_ev L (a * b) z hz).unique
        ((hasDerivAt_ev L a z hz).mul (hasDerivAt_ev L b z hz))
      change ev L z (diff L (a * b)) = ev L z (diff L a) * ev L z b +
        ev L z a * ev L z (diff L b) at h
      change ev L z (diff L (a * b)) = ev L z a * ev L z (diff L b) +
        ev L z b * ev L z (diff L a)
      linear_combination h)

end Periodic
end GammaMeasure
