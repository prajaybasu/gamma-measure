module
public import GammaFiniteHeight
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.Basis.Submodule

/-! Integer spans of two rational bases are commensurable. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Module Finset Polynomial NumberField AddSubgroup

def basisLattice {K ι : Type*} [Field K] [Algebra ℚ K] (b : Basis ι ℚ K) : AddSubgroup K :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup

theorem basis_lattice_clear {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  classical
  let coeff (ij : ι × κ) := c.repr (b ij.1) ij.2
  let n := ∏ ij, (coeff ij).den
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun ij _ => (coeff ij).den_ne_zero), ?_⟩
  have gen (i : ι) : n • b i ∈ basisLattice c := by
    have hx : n • b i = ∑ j, (n • (coeff (i,j))) • c j := by
           conv_lhs => rw [← c.sum_repr (b i)]
           simp only [Finset.smul_sum, smul_assoc, coeff]
    rw [hx]
    apply AddSubgroup.sum_mem
    intro j _
    let a := coeff (i,j)
    obtain ⟨k, hk⟩ : a.den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i,j))
    have eqn : n • a = ((k:ℤ)*a.num:ℤ) := by
      change (n:ℚ)*a = _
      have iden := (div_eq_iff (Nat.cast_ne_zero.mpr a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp
          a.num_div_den
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, iden]
      ring
    change (n • a) • c j ∈ _
    rw [eqn,Int.cast_smul_eq_zsmul ℚ]
    exact (basisLattice c).zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
  rintro _ ⟨x,hx,rfl⟩
  let I := Submodule.span ℤ (Set.range b)
  have xb : (x:K) = ∑ i, ((b.restrictScalars ℤ).repr (⟨x,hx⟩:I) i) • b i := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Basis.restrictScalars_apply] using
      (congrArg Subtype.val ((b.restrictScalars ℤ).sum_repr (⟨x,hx⟩:I))).symm
  change n • x ∈ _
  nth_rw 1 [xb]
  rw [Finset.smul_sum]
  exact (basisLattice c).sum_mem (fun i _ => by
    rw [smul_comm]; exact (basisLattice c).zsmul_mem (gen i) _)

/-- One scaled copy of the first lattice lies inside the second with finite index. -/
theorem basis_lattice_comparison {K ι κ : Type*} [Field K] [Algebra ℚ K] [Finite ι] [Finite κ]
    (b : Basis ι ℚ K) (c : Basis κ ℚ K) :
    ∃ n : ℕ, n ≠ 0 ∧ (basisLattice b).map (nsmulAddMonoidHom n) ≤ basisLattice c ∧
      ((basisLattice b).map (nsmulAddMonoidHom n)).relIndex (basisLattice c) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨n,hn,inc⟩ := basis_lattice_clear b c
  obtain ⟨m,hm,rev⟩ := basis_lattice_clear c b
  refine ⟨n,hn,inc,?_⟩
  have sub : (basisLattice c).map (nsmulAddMonoidHom (n*m)) ≤
      (basisLattice b).map (nsmulAddMonoidHom n) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨m • x, rev ⟨x,hx,rfl⟩,?_⟩
    exact (mul_smul n m x).symm
  let S := Submodule.span ℤ (Set.range c)
  let : Module.Free ℤ S := Module.Free.of_basis (c.restrictScalars ℤ)
  let : Module.Finite ℤ S := Module.Finite.of_basis (c.restrictScalars ℤ)
  let : Module.Free ℤ (basisLattice c).toIntSubmodule := ‹Module.Free ℤ S›
  let : Module.Finite ℤ (basisLattice c).toIntSubmodule := ‹Module.Finite ℤ S›
  have dv := AddSubgroup.relIndex_dvd_of_le_left (basisLattice c) sub
  rw [AddSubgroup.relIndex_map_nsmul] at dv
  intro zero
  rw [zero,zero_dvd_iff] at dv
  exact (pow_ne_zero _ (mul_ne_zero hn hm)) dv

theorem integral_basis_lattice (K : Type*) [Field K] [NumberField K] :
    basisLattice (integralBasis K) = integralLattice K := by
  ext x
  exact mem_span_integralBasis K

theorem basis_lattice_powers {K : Type*} [Field K] [Algebra ℚ K] (pb : PowerBasis ℚ K) :
    basisLattice pb.basis = powerLattice pb.gen pb.dim := by
  apply le_antisymm
  · change (Submodule.span ℤ (Set.range pb.basis)).toAddSubgroup ≤ _
    apply (show Submodule.span ℤ (Set.range pb.basis) ≤ (powerLattice pb.gen
        pb.dim).toIntSubmodule from ?_)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [pb.basis_eq_pow]
    exact power_lattice_contains pb.gen i.isLt
  · suffices ∀ k ≤ pb.dim, powerLattice pb.gen k ≤ basisLattice pb.basis from this _ le_rfl
    intro k
    induction k with
    | zero => simp [powerLattice]
    | succ k ih =>
      intro hk
      apply sup_le (ih (by omega))
      exact zmultiples_le.mpr (by
        rw [← pb.basis_eq_pow ⟨k,by omega⟩]
        exact Submodule.subset_span (Set.mem_range_self _))

theorem finiteHeight_le_leadingCoeff_of_powerBasis {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (Q : Polynomial ℤ) (hQ : Q ≠ 0)
    (hd : pb.dim = Q.natDegree) (root : Q.eval₂ (Int.castRingHom K) pb.gen = 0) :
    finiteHeight pb.gen ≤ Q.leadingCoeff.natAbs := by
  obtain ⟨n,hn,inc,idx⟩ := basis_lattice_comparison (integralBasis K) pb.basis
  rw [integral_basis_lattice,basis_lattice_powers,hd] at inc idx
  apply finite_height_of_lattice_indices pb.gen Q hQ root _ inc idx
  intro k
  rw [← finiteHeight_pow, finiteHeight_eq_relIndex]
  let f := nsmulAddMonoidHom (α := K) n
  let O := integralLattice K
  let x := pb.gen ^ k
  have comm : (latticeEnlargement O x).map f = latticeEnlargement (O.map f) x := by
    unfold latticeEnlargement
    rw [AddSubgroup.map_sup,AddSubgroup.map_map,AddSubgroup.map_map]
    congr 2
    ext t
    exact map_nsmul (AddMonoidHom.mulLeft x) n t |>.symm
  have inj := AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (M := K) hn
  exact le_of_eq (by
    change (O.relIndex (latticeEnlargement O x):ℝ) = ((O.map f).relIndex (latticeEnlargement
        (O.map f) x):ℝ)
    rw [← comm,relIndex_map_map_of_injective _ _ inj])

end GammaMeasure
