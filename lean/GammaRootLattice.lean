module
public import GammaChartHeight
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The leading coefficient bounds each index increment in the lattice of powers of a root. -/
@[expose] public noncomputable section
namespace GammaMeasure
open AddSubgroup Finset Polynomial

theorem cyclic_extension_index {G : Type*} [AddCommGroup G] (L : AddSubgroup G)
    (x : G) (c : ℤ) (hc : c • x ∈ L) :
    L.relIndex (L ⊔ zmultiples x) ∣ c.natAbs := by
  rw [relIndex_sup_left,← range_zmultiplesHom,← index_comap]
  rw [← Int.index_zmultiples]
  exact index_dvd_of_le (zmultiples_le.mpr hc)

def powerLattice {K : Type*} [Field K] (z : K) : ℕ → AddSubgroup K
  | 0 => ⊥
  | k+1 => powerLattice z k ⊔ zmultiples (z^k)

theorem power_lattice_contains {K : Type*} [Field K] (z : K) {i k : ℕ} (hi : i < k) :
    z^i ∈ powerLattice z k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eqn : i=k
    · subst i; exact (le_sup_right : zmultiples (z^k) ≤ powerLattice z (k+1)) (mem_zmultiples _)
    · exact (le_sup_left : powerLattice z k ≤ powerLattice z (k+1)) (ih (by omega))

theorem power_lattice_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (root : Q.eval₂ (Int.castRingHom K) z = 0) (k : ℕ) :
    (powerLattice z Q.natDegree).relIndex (powerLattice z (Q.natDegree+k)) ∣
        Q.leadingCoeff.natAbs^k := by
  have step (j : ℕ) : (powerLattice z (Q.natDegree+j)).relIndex (powerLattice z
      (Q.natDegree+j+1)) ∣ Q.leadingCoeff.natAbs := by
    apply cyclic_extension_index
    let L := powerLattice z (Q.natDegree+j)
    have sumMem : ∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j) ∈ L := by
      apply L.sum_mem
      intro i hi
      rw [← zsmul_eq_mul]
      exact L.zsmul_mem (power_lattice_contains z (Nat.add_lt_add_right (mem_range.mp hi) j)) _
    apply L.neg_mem sumMem |> Eq.mpr ?_
    congr 1
    rw [zsmul_eq_mul,← eq_neg_of_add_eq_zero_left (show
      (Q.leadingCoeff:K)*z^(Q.natDegree+j)+(∑ i ∈ range Q.natDegree, (Q.coeff i:K)*z^(i+j))=0 by
        rw [eval₂_eq_sum_range,sum_range_succ] at root
        simp only [Int.coe_castRingHom] at root
        simp_rw [pow_add,← mul_assoc,← sum_mul]
        rw [← add_mul,add_comm]
        simpa only [coeff_natDegree,root,zero_mul] using congrArg (fun w : K => w*z^j) root)]
  induction k with
  | zero => simp
  | succ k ih =>
    have inc : ∀ j, powerLattice z Q.natDegree ≤ powerLattice z (Q.natDegree+j) := by
      intro j; induction j with
      | zero => simp
      | succ j ih => exact ih.trans le_sup_left
    rw [Nat.add_succ,pow_succ,← relIndex_mul_relIndex _ _ _ (inc k) (show powerLattice z
        (Q.natDegree+k) ≤ powerLattice z (Q.natDegree+k+1) from le_sup_left)]
    exact Nat.mul_dvd_mul ih (step k)
/-- Multiplication by z^k takes the first d powers into the first d+k. -/
theorem shifted_mem_power_lattice {K : Type*} [Field K] (z : K) (k d : ℕ) :
    ∀ x ∈ powerLattice z d, z^k*x ∈ powerLattice z (d+k) := by
  induction d with
  | zero => simp [powerLattice]
  | succ d ih =>
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨e,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have inc : powerLattice z (d+k) ≤ powerLattice z (d+1+k) := by
      rw [show d+1+k=(d+k)+1 by omega]; exact le_sup_left
    rw [mul_add,show z^k*(e • z^d) = e • z^(k+d) by simp only [zsmul_eq_mul,pow_add]; ring]
    exact add_mem (inc (ih _ ha)) (zsmul_mem (power_lattice_contains z (by omega : k+d<d+1+k)) _)

def latticeEnlargement {K : Type*} [Field K] (L : AddSubgroup K) (x : K) :=
  L ⊔ L.map (AddMonoidHom.mulLeft x)

/-- A fixed full sublattice has a single comparison factor for all powers k. -/
theorem lattice_enlargement_index {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (k : ℕ) :
    L.relIndex (latticeEnlargement L (z^k)) ≤ L.relIndex (powerLattice z
        Q.natDegree)*Q.leadingCoeff.natAbs^k := by
  let A := powerLattice z Q.natDegree
  let B := powerLattice z (Q.natDegree+k)
  have ab : A≤B := by
    dsimp [A,B]; induction k with
    | zero => simp
    | succ k ih => exact ih.trans le_sup_left
  have contain : latticeEnlargement L (z^k) ≤ B := by
    refine sup_le (hL.trans ab) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact shifted_mem_power_lattice z k _ a (hL ha)
  have dv := power_lattice_index z Q root k
  have pos : 0<Q.leadingCoeff.natAbs^k := pow_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr
      hQ)) _
  have nz : A.relIndex B≠0 := fun zero => pos.ne' (zero_dvd_iff.mp (zero ▸ dv))
  have eqn := relIndex_mul_relIndex L A B hL ab
  have total := (mul_ne_zero hi nz : L.relIndex A*A.relIndex B≠0)
  rw [eqn] at total
  exact (relIndex_le_of_le_right contain total).trans (eqn ▸ Nat.mul_le_mul_left _
      (Nat.le_of_dvd pos dv))

/-- Taking arbitrarily high powers removes the commensurability constant. -/
theorem finite_height_of_lattice_indices {K : Type*} [Field K] (z : K) (Q : Polynomial ℤ)
    (hQ : Q ≠ 0) (root : Q.eval₂ (Int.castRingHom K) z = 0) (L : AddSubgroup K)
    (hL : L ≤ powerLattice z Q.natDegree) (hi : L.relIndex (powerLattice z Q.natDegree) ≠ 0)
    (v : ℝ) (hpow : ∀ k : ℕ, v^k ≤ L.relIndex (latticeEnlargement L (z^k))) :
    v ≤ Q.leadingCoeff.natAbs := by
  by_contra! hv
  have cpos : (0:ℝ)<Q.leadingCoeff.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L.relIndex (powerLattice z Q.natDegree):ℝ)
      ((one_lt_div cpos).mpr hv)
  rw [div_pow,lt_div_iff₀ (pow_pos cpos k)] at hk
  have up := lattice_enlargement_index z Q hQ root L hL hi k
  exact hk.not_ge ((hpow k).trans (by exact_mod_cast up))

end GammaMeasure
