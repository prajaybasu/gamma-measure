module
public import GammaUniformPrime
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-! The irrationality exponent as an extended nonnegative real number. -/
@[expose] public noncomputable section
namespace GammaMeasure
open Filter Set
open scoped ENNReal Topology

/-- The supremum of the exponents for which reduced fractions with arbitrarily large
denominator approximate `x` with error strictly less than the denominator to that
negative power. The value can be infinite. -/
def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : ∃ᶠ q : ℕ in atTop, ∃ a : ℤ, a.natAbs.Coprime q ∧
    |x - (a : ℝ) / q| < (q : ℝ) ^ (-t)), ENNReal.ofReal t

/-- An eventual lower bound at every exponent above `J` bounds the supremum by `J`. -/
theorem irrationalityExponent_le_of_eventual {x : ℝ} {J : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q : ℝ) ^ (-((J : ℝ) + ε)) < |x - (a : ℝ) / q|) :
    irrationalityExponent x ≤ J := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  have bound : t ≤ (J : ℝ) := by
    by_contra! hlt
    obtain ⟨Q, hQ⟩ := h (t - J) (sub_pos.mpr hlt)
    obtain ⟨q, hq, a, hred, happ⟩ := frequently_atTop.mp ht Q
    have hl := hQ q hq a hred
    rw [show (J : ℝ) + (t - J) = t by ring] at hl
    exact (lt_asymm hl happ)
  simpa using ENNReal.ofReal_le_ofReal bound

/-- Fractions of any fixed denominator other than `x` itself stay a positive distance away. -/
private theorem eventually_separated (x : ℝ) (q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ a : ℤ, x ≠ a / (q : ℝ) → ε ≤ dist x (a / (q : ℝ)) := by
  let f : ℤ → ℝ := fun a ↦ (q : ℝ)⁻¹ * a
  have hf : IsClosedMap f :=
    (isClosedMap_smul₀ (q : ℝ)⁻¹).comp Int.isClosedEmbedding_coe_real.isClosedMap
  have hc := hf {a | f a ≠ x} (isClosed_discrete _)
  have hx : x ∉ f '' {a | f a ≠ x} := fun ⟨_, h, e⟩ ↦ h e
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hx)
  refine (ge_mem_nhds hδ).mono fun ε he a hax ↦ le_of_not_gt fun h ↦ ?_
  have eqn : f a = a / (q : ℝ) := by simp [f, div_eq_inv_mul]
  have hm : f a ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, eqn, dist_comm]
    exact h.trans_le he
  exact hball hm ⟨a, fun h ↦ hax (eqn ▸ h.symm), rfl⟩

/-- For a positive exponent below a Liouville exponent, one can use constant one and
reduced fractions with arbitrarily large denominators. -/
private theorem frequently_reduced {s t x : ℝ} (hx : LiouvilleWith s x)
    (ht : 0 < t) (hts : t < s) :
    ∃ᶠ q : ℕ in atTop, ∃ a : ℤ, a.natAbs.Coprime q ∧ |x - (a : ℝ) / q| < (q : ℝ) ^ (-t) := by
  refine frequently_atTop.mpr fun Q ↦ ?_
  have hgap := (Set.finite_le_nat Q).eventually_all.mpr
    (fun q _ ↦ eventually_separated x q)
  have lim := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨hn, hg⟩, m, hne, hlt⟩ :=
    (((eventually_gt_atTop (0 : ℕ)).and (lim.eventually hgap)).and_frequently
      (hx.frequently_lt_rpow_neg hts)).exists
  let r : ℚ := (m : ℚ) / n
  have hr : (r : ℝ) = (m : ℝ) / n := by simp [r]
  have he : (r.num : ℝ) / r.den = (m : ℝ) / n := (Rat.cast_def r).symm.trans hr
  have hd : r.den ≤ n := by
    have hi : (0 : ℤ) < n := by exact_mod_cast hn
    have hdiv : (Rat.divInt m (n : ℤ)).den ≤ n := by
      exact_mod_cast Int.le_of_dvd hi (Rat.den_dvd m (n : ℤ))
    simpa [r, Rat.divInt_eq_div] using hdiv
  have hQ : Q ≤ r.den := by
    by_contra! h
    have gap := hg r.den h.le r.num (he ▸ hne)
    rw [Real.dist_eq, he] at gap
    exact hlt.not_ge gap
  refine ⟨r.den, hQ, r.num, r.reduced, he ▸ hlt.trans_le ?_⟩
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr r.pos)
    (by exact_mod_cast hd) (neg_nonpos.mpr ht.le)

/-- Mathlib's Liouville exponents have exactly the same supremum. -/
theorem irrationalityExponent_eq_iSup_liouvilleWith (x : ℝ) :
    irrationalityExponent x = ⨆ (t : ℝ) (_ : LiouvilleWith t x), ENNReal.ofReal t := by
  apply le_antisymm
  · refine iSup_le fun t ↦ iSup_le fun h ↦ le_iSup₂_of_le t ?_ le_rfl
    have hne : ∀ᶠ q : ℕ in atTop, ∀ a : ℤ, a.natAbs.Coprime q → x ≠ a / (q : ℝ) := by
      by_cases hx : ∃ r : ℚ, (r : ℝ) = x
      · obtain ⟨r, rfl⟩ := hx
        refine (eventually_gt_atTop r.den).mono fun q hq a hred hcast ↦ ?_
        have e : r = (a : ℚ) / q := by exact_mod_cast hcast
        have hp : (0 : ℤ) < q := by exact_mod_cast r.pos.trans hq
        have hh := Rat.den_div_eq_of_coprime (a := a) (b := (q : ℤ)) hp (by simpa using hred)
        have hd : r.den = q := by exact_mod_cast e ▸ hh
        omega
      · exact .of_forall fun q a _ h ↦ hx ⟨(a : ℚ) / q, by simpa using h.symm⟩
    refine ⟨1, (((eventually_gt_atTop (0 : ℕ)).and hne).and_frequently h).mono ?_⟩
    rintro q ⟨⟨hq, hn⟩, a, hred, hlt⟩
    exact ⟨a, hn a hred, by rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg q)]⟩
  · refine iSup_le fun s ↦ iSup_le fun hs ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨t, ht, hl, hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hp : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt hl)
    have hts := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hu
    exact hl.not_ge (le_iSup₂_of_le t (frequently_reduced hs hp hts) le_rfl)

theorem not_liouvilleWith_of_irrationalityExponent_le {x t : ℝ} {J : ℕ}
    (h : irrationalityExponent x ≤ J) (ht : (J : ℝ) < t) : ¬ LiouvilleWith t x := by
  intro hx
  rw [irrationalityExponent_eq_iSup_liouvilleWith] at h
  have hc := (le_iSup₂_of_le t hx le_rfl).trans h
  have hu : ENNReal.ofReal (J : ℝ) < ENNReal.ofReal t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg J)).mpr ht
  exact hu.not_ge (by simpa using hc)

namespace UniformLaw

theorem quarter_irrationalityExponent_le :
    irrationalityExponent (Real.Gamma (1 / 4)) ≤ 909688988913294915201 := by
  exact irrationalityExponent_le_of_eventual (J := 909688988913294915201)
    (quarter_exponent_table_free)

theorem third_irrationalityExponent_le :
    irrationalityExponent (Real.Gamma (1 / 3)) ≤ 486668488680482058001 := by
  exact irrationalityExponent_le_of_eventual (J := 486668488680482058001)
    (third_exponent_table_free)

theorem quarter_not_liouvilleWith
    {t : ℝ} (ht : 909688988913294915201 < t) : ¬ LiouvilleWith t (Real.Gamma (1 / 4)) :=
  not_liouvilleWith_of_irrationalityExponent_le (J := 909688988913294915201)
    (quarter_irrationalityExponent_le) ht

theorem third_not_liouvilleWith
    {t : ℝ} (ht : 486668488680482058001 < t) : ¬ LiouvilleWith t (Real.Gamma (1 / 3)) :=
  not_liouvilleWith_of_irrationalityExponent_le (J := 486668488680482058001)
    (third_irrationalityExponent_le) ht

end UniformLaw
end GammaMeasure
