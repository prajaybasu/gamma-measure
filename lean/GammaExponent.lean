module
public import GammaExponentStatement
public import GammaIrrationalityExponent

/-! Proof of the Mathlib-only specification for both Gamma values. -/
@[expose] public section
namespace GammaExponent
open GammaMeasure GammaMeasure.UniformLaw Set Real

private def Bounds (x J : ℝ) : Prop :=
  (∀ ν : ℝ, J < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
    (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / q|) ∧
  sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
    0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ J ∧
  (∀ p q : ℤ, 0 < q →
    let h := Real.log (max |(p : ℝ)| (q : ℝ))
    10 ^ 6 ≤ h → Real.exp (-J * h) < |x - (p : ℝ) / q|)

private theorem prove_bounds {x J : ℝ} (hx : |x| < 4) (hJ : 0 ≤ J)
    (eff : ∀ (p : ℤ) (q : ℕ), 0 < q → 1000000 ≤ rationalLogHeight p q →
      exp (-J * rationalLogHeight p q) < |(p : ℝ) / q - x|) : Bounds x J := by
  have eventual (ν : ℝ) (hν : J < ν) : ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ)^(-ν) ≤ |x - (p : ℝ)/q| := by
    let ε := ν-J
    have he : 0 < ε := sub_pos.mpr hν
    let L := max 1000000 (J * log 5 / ε)
    obtain ⟨N,hN⟩ := exists_nat_gt (exp L)
    refine ⟨(N:ℤ)+2, by omega, ?_⟩
    intro p q hq
    lift q to ℕ using (by omega : 0 ≤ q)
    have pos : 1 < q := by omega
    have hlog : L < log (q:ℝ) := by
      rw [← exp_lt_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < q))]
      exact hN.trans_le (by exact_mod_cast (by omega : N ≤ q))
    have loss := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hlog)
    have h := height_to_denominator x hx 1000000 J ε hJ he p q pos
      ((le_max_left _ _).trans hlog.le) (by linarith only [loss]) (by
        rw [abs_sub_comm]; exact eff p q (by omega))
    simpa [ε] using h.le
  refine ⟨eventual, ?_, ?_⟩
  · let S := {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ)^(-ν)}}
    change sSup S ≤ J
    rcases S.eq_empty_or_nonempty with hs|hs
    · simpa [hs] using hJ
    apply csSup_le hs
    intro ν hν
    obtain ⟨hp,hi⟩ := hν
    have hp' : 0 < ν := hp
    by_contra! hlt
    obtain ⟨Q,hQ,hbound⟩ := eventual ν hlt
    let box := (Icc (-5*Q) (5*Q) : Set ℤ) ×ˢ (Icc (0:ℕ) Q.toNat)
    have fin : box.Finite := (finite_Icc ..).prod (finite_Icc ..)
    apply hi
    apply (fin.image (fun v : ℤ × ℕ ↦ (v.1 : ℚ)/v.2)).subset
    rintro r ⟨hd, _, good⟩
    have hc := Rat.cast_def (K := ℝ) r
    have dq : (r.den : ℤ) < Q := by
      by_contra! h
      have bad := hbound r.num r.den h
      rw [Int.cast_natCast, ← hc] at bad
      exact good.not_ge bad
    have dp : (0:ℝ) < r.den := by exact_mod_cast r.pos
    have er : |x - (r:ℝ)| ≤ 1 := good.le.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ r.den))
        (neg_nonpos.mpr hp'.le))
    have nr : |(r:ℝ)| < 5 := by
      have tri := abs_sub_le (r:ℝ) x 0
      rw [sub_zero, sub_zero, abs_sub_comm] at tri
      linarith
    rw [hc, abs_div, abs_of_pos dp, div_lt_iff₀ dp] at nr
    have ni : |r.num| < 5 * (r.den:ℤ) := by exact_mod_cast nr
    refine ⟨(r.num,r.den), ⟨?_, by exact ⟨Nat.zero_le _, by omega⟩⟩, Rat.num_div_den r⟩
    change -5*Q ≤ r.num ∧ r.num ≤ 5*Q
    have := abs_lt.mp ni
    omega
  · intro p q hq
    lift q to ℕ using hq.le
    simp only [Int.cast_natCast]
    rw [abs_sub_comm]
    intro high
    exact eff p q (by omega) (by norm_num [rationalLogHeight] at high ⊢; exact high)

/-- Table-free bounds for both Gamma values, with no additional inputs. -/
theorem main : Statement :=
  ⟨prove_bounds quarter_inputs.2 (by norm_num) quarter_effective_table_free,
   prove_bounds third_inputs.2 (by norm_num) third_effective_table_free⟩

end GammaExponent
