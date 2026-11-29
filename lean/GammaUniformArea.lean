module
public import GammaUniformChord
public import GammaUniformTiles
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Transfer between clipped-disk area and discrete node counts. Plane
coordinates are ordered as (ordinate, abscissa) for integration over rows. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Finset Real Set MeasureTheory
open scoped Interval

def clipArea (R h : ℝ) :=
  let u := arcsin (h/R)
  R^2*(2*u + sin (2*u))

private def region (R h : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun y => -chord R y) (chord R) (Set.Icc (-h) h)

private theorem region_area {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (volume.prod volume) (region R h) = ENNReal.ofReal (clipArea R h) := by
  have c : Continuous (chord R) := by unfold chord; fun_prop
  have id : ((chord R) - fun y => -chord R y) = fun y => 2*chord R y := by
    ext y; simp; ring
  rw [region, volume_regionBetween_eq_integral (μ := volume) (f := fun y => -chord R y)
    c.neg.continuousOn.integrableOn_Icc
    c.continuousOn.integrableOn_Icc measurableSet_Icc (fun y _ => by
      have := sqrt_nonneg (R^2-y^2); dsimp [chord]; linarith)]
  congr 1
  rw [id, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).1

private def rect (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Set.Icc (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Set.Icc (w.re-1/2) (w.re+1/2)

private theorem rect_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rect hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rect, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]

/-- A uniform lower bound even when an entire cap of the disk lies outside
the allowed rows. R and h are in units of the real period. -/
theorem clipped_count_lower (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : R ≤ (W : ℝ) / 2 - padding hex) (rows : h ≤ (k : ℝ) * latticeSpacing hex) :
    clipArea R h ≤ (diskColumns hex (2*k+1) W).card * latticeSpacing hex := by
  let I := diskColumns hex (2*k+1) W
  have incl : region R h ⊆ ⋃ i ∈ I, rect hex i := by
    rintro ⟨y,x⟩ ⟨⟨lo,hi⟩,xl,xh⟩
    let z : ℂ := ⟨x,y⟩
    have yc : |y| ≤ R := (abs_le.mpr ⟨lo,hi⟩).trans cap
    have sq : 0 ≤ R^2-y^2 := by
      have := sq_le_sq.mpr (yc.trans_eq (abs_of_pos rp).symm)
      linarith
    have xc : |x| ≤ chord R y := abs_le.mpr ⟨xl.le,xh.le⟩
    have xs := sq_le_sq.mpr (xc.trans_eq (abs_of_nonneg (sqrt_nonneg _)).symm)
    have norm : ‖z‖ ≤ R := by
      have eqn := Complex.sq_norm z
      change ‖z‖^2=x*x+y*y at eqn
      change x^2 ≤ (sqrt (R^2-y^2))^2 at xs
      nlinarith [Real.sq_sqrt sq]
    obtain ⟨i,mem,hz⟩ := inside_tiles hex k W (z := z) (norm.trans radius)
      ((abs_le.mpr ⟨lo,hi⟩).trans rows)
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨mem, ?_⟩⟩
    have ⟨a,b⟩ := abs_le.mp hz.1
    have ⟨c,d⟩ := abs_le.mp hz.2
    change (_ ≤ y ∧ y ≤ _) ∧ (_ ≤ x ∧ x ≤ _)
    change _ ≤ x - _ at a
    change x - _ ≤ _ at b
    change _ ≤ y - _ at c
    change y - _ ≤ _ at d
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have bound := (measure_mono (μ := volume.prod volume) incl).trans
    (measure_biUnion_finset_le I (rect hex))
  simp only [rect_area, Finset.sum_const, nsmul_eq_mul, region_area rp hp cap] at bound
  have := spacing_pos hex
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ (I.card:ℝ)*latticeSpacing hex)).1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact bound


private def rectOpen (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Ioo (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Ioo (w.re-1/2) (w.re+1/2)

private theorem rectOpen_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rectOpen hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rectOpen, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]

private theorem interior_disjoint (hex : Bool) (k W : ℕ) :
    Set.PairwiseDisjoint (diskColumns hex (2*k+1) W : Set (ℤ × ℤ)) (rectOpen hex) := by
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  rintro ⟨y,x⟩ ⟨⟨yi,iy⟩,xi,ix⟩ ⟨⟨yj,jy⟩,xj,jx⟩
  have parI := (Finset.mem_filter.mp hi).2.1
  have parJ := (Finset.mem_filter.mp hj).2.1
  obtain ⟨xi',yi'⟩ := tile_components hex i.1 i.2
  obtain ⟨xj',yj'⟩ := tile_components hex j.1 j.2
  change (columnNode hex 1 i).im - _ < y at yi
  change y < (columnNode hex 1 i).im + _ at iy
  change (columnNode hex 1 j).im - _ < y at yj
  change y < (columnNode hex 1 j).im + _ at jy
  rw [yi'] at yi iy
  rw [yj'] at yj jy
  have v := spacing_pos hex
  have low : (i.2:ℝ) < (j.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have high : (j.2:ℝ) < (i.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have low' : i.2 < j.2+1 := by exact_mod_cast low
  have high' : j.2 < i.2+1 := by exact_mod_cast high
  have eqy : i.2=j.2 := by omega
  change (columnNode hex 1 i).re - _ < x at xi
  change x < (columnNode hex 1 i).re + _ at ix
  change (columnNode hex 1 j).re - _ < x at xj
  change x < (columnNode hex 1 j).re + _ at jx
  rw [xi'] at xi ix
  rw [xj'] at xj jx
  have lx : i.1 < j.1 + 2 := by exact_mod_cast (by linarith : (i.1:ℝ) < (j.1:ℝ)+2)
  have ux : j.1 < i.1 + 2 := by exact_mod_cast (by linarith : (j.1:ℝ) < (i.1:ℝ)+2)
  rw [eqy] at parI
  exact ne (Prod.ext (by omega) eqy)

private theorem open_tiles_subset (hex : Bool) (k W : ℕ) {R h : ℝ}
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (⋃ i ∈ diskColumns hex (2*k+1) W, rectOpen hex i) ⊆ region R h := by
  rintro ⟨y,x⟩ mem
  obtain ⟨i,mem⟩ := mem_iUnion.mp mem
  obtain ⟨ok,⟨⟨yl,yh⟩,xl,xh⟩⟩ := mem_iUnion.mp mem
  let z : ℂ := ⟨x,y⟩
  have tile : inTile hex i z := by
    change (columnNode hex 1 i).im - _ < y at yl
    change y < (columnNode hex 1 i).im + _ at yh
    change (columnNode hex 1 i).re - _ < x at xl
    change x < (columnNode hex 1 i).re + _ at xh
    change |x-_| ≤ _ ∧ |y-_| ≤ _
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨disk,strip⟩ := tiles_inside hex k W ok tile
  have norm := disk.trans_lt radius
  have sq := pow_lt_pow_left₀ norm (norm_nonneg z) (by decide : 2 ≠ 0)
  have eqn := Complex.sq_norm z
  change ‖z‖^2=x*x+y*y at eqn
  have xx : x^2 < R^2-y^2 := by linarith only [sq,eqn]
  have side : |x| < chord R y := (Real.lt_sqrt (abs_nonneg x)).2 (by simpa using xx)
  exact ⟨abs_le.mp (strip.trans rows),abs_lt.mp side⟩

/-- An upper bound from disjoint tile interiors. A strictly larger outer
radius permits open horizontal chords at the boundary. -/
theorem clipped_count_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (diskColumns hex (2*k+1) W).card * latticeSpacing hex ≤ clipArea R h := by
  let I := diskColumns hex (2*k+1) W
  have incl := open_tiles_subset hex k W radius rows
  have comparison := measure_mono (μ := volume.prod volume) incl
  rw [measure_biUnion_finset (interior_disjoint hex k W)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo),region_area rp hp cap] at comparison
  simp only [rectOpen_area, Finset.sum_const, nsmul_eq_mul] at comparison
  have normed := ENNReal.toReal_mono ENNReal.ofReal_ne_top comparison
  have ar : 0 ≤ clipArea R h := by
    rw [clipArea, ← (chord_integrals rp hp cap).1]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x _
    exact mul_nonneg (by norm_num) (sqrt_nonneg _)
  simpa [ENNReal.toReal_mul, (spacing_pos hex).le, ar] using normed


private def weight (p : ℝ × ℝ) := p.1^2+p.2^2

private theorem weight_box_integrable {a b c d : ℝ} :
    IntegrableOn weight (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold weight
  fun_prop

private theorem weighted_box (y x v : ℝ) (vp : 0 < v) :
    ∫ p in Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2),
      weight p ∂volume.prod volume = v*(y^2+x^2+(1+v^2)/12) := by
  have integ : IntegrableOn weight
      (Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2)) (volume.prod volume) :=
    weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ integ]
  have inner (w : ℝ) : (∫ u in Ioo (x-1/2) (x+1/2), weight (w,u)) = w^2 + x^2 + 1/12 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : x-1/2 ≤ x+1/2)]
    change (∫ u in x-1/2..x+1/2, w^2+u^2) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
      intervalIntegral.integral_const,integral_pow]
    simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
    ring
  simp_rw [inner]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : y-v/2 ≤ y+v/2)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    intervalIntegrable_const, intervalIntegral.integral_add
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..)
      intervalIntegrable_const,
    integral_pow, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
  ring

private theorem region_integrable {R h : ℝ} (rp : 0 ≤ R) :
    IntegrableOn weight (region R h) (volume.prod volume) := by
  apply (weight_box_integrable (a := -h) (b := h) (c := -R) (d := R)).mono_set
  rintro ⟨y,x⟩ ⟨hy,xl,xu⟩
  have ch : chord R y ≤ R := sqrt_le_iff.mpr ⟨rp, by linarith [sq_nonneg y]⟩
  exact ⟨hy, by dsimp at xl xu ch ⊢; exact ⟨by linarith,by linarith⟩⟩

def clipMoment (R h : ℝ) :=
  let u := arcsin (h/R)
  R^4*(u + sin (2*u)/3 - sin (4*u)/12)

private theorem region_moment {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (∫ p in region R h, weight p ∂volume.prod volume) = clipMoment R h := by
  classical
  have ct : Continuous (chord R) := by unfold chord; fun_prop
  have meas : MeasurableSet (region R h) :=
    measurableSet_regionBetween ct.neg.measurable ct.measurable measurableSet_Icc
  rw [← integral_indicator meas,
    integral_prod _ ((integrable_indicator_iff meas).2 (region_integrable rp.le))]
  have slice (y : ℝ) :
      (∫ x : ℝ, (region R h).indicator weight (y,x)) =
        (Set.Icc (-h) h).indicator (chordEnergy R) y := by
    by_cases hy : y ∈ Set.Icc (-h) h
    · rw [Set.indicator_of_mem hy]
      let w := chord R y
      have pos : 0 ≤ w := sqrt_nonneg _
      have eqn : (fun x : ℝ => (region R h).indicator weight (y,x)) =
          (Ioo (-w) w).indicator (fun x => y^2+x^2) := by
        funext x
        by_cases hx : x ∈ Ioo (-w) w
        · exact (Set.indicator_of_mem (show (y,x) ∈ region R h from ⟨hy,hx⟩) _).trans
            (Set.indicator_of_mem hx (fun x : ℝ => y^2+x^2)).symm
        · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (by
            exact fun m => hx m.2 : (y,x) ∉ region R h)]
      rw [eqn,integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -w ≤ w), intervalIntegral.integral_add
          intervalIntegrable_const
          ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
        intervalIntegral.integral_const,integral_pow]
      change _ = 2*w^3/3+2*y^2*w
      simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
      ring
    · rw [Set.indicator_of_notMem hy]
      have eqn (x : ℝ) : (region R h).indicator weight (y,x) = 0 :=
        Set.indicator_of_notMem (fun (m : (y,x) ∈ region R h) => hy m.1) _
      simp_rw [eqn]
      simp
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).2

/-- The clipped disk's polar moment bounds the actual discrete second
moment. The exact correction for the internal moment of every tile is retained. -/
theorem clipped_node_energy_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    let I := diskColumns hex (2*k+1) W
    latticeSpacing hex * ((∑ i ∈ I, ‖columnNode hex 1 i‖^2) +
      I.card*((1+latticeSpacing hex^2)/12)) ≤ clipMoment R h := by
  intro I
  have incl := open_tiles_subset hex k W radius rows
  have reg := region_integrable (h := h) rp.le
  have cmp := setIntegral_mono_set reg (Filter.Eventually.of_forall
    (fun p => (by dsimp [weight]; positivity : 0 ≤ weight p))) incl.eventuallySubset
  change (∫ z in ⋃ i ∈ I, rectOpen hex i, weight z ∂volume.prod volume) ≤ _ at cmp
  rw [region_moment rp hp cap, integral_biUnion_finset I (s := rectOpen hex)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo) (interior_disjoint hex k W)
    (fun i _ => weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self))] at cmp
  change (∑ i ∈ I, ∫ p in rectOpen hex i, weight p ∂volume.prod volume) ≤ _ at cmp
  have each (i : ℤ × ℤ) : (∫ p in rectOpen hex i, weight p ∂volume.prod volume) =
      latticeSpacing hex * (‖columnNode hex 1 i‖^2 + (1+latticeSpacing hex^2)/12) := by
    rw [rectOpen,weighted_box _ _ _ (spacing_pos hex),Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  simpa only [each, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using cmp

end GammaMeasure.UniformLaw
