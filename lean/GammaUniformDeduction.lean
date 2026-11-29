module
public import GammaUniformTransport

/-! Discharge both degree-uniform budgets using the normalized disk coordinates. -/
@[expose] public noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset
namespace Realization
variable {hex : Bool} {c : DiskCell} {i : NormalizedInput}

theorem arithmetic (h : Realization hex c i) :
    c.cost hex+log 3/c.x = i.scale^2*i.cost hex ∧
    c.growth hex = i.scale^2*i.growth hex ∧ c.common hex = i.scale^2*i.common hex := by
  have tp := h.tp
  have wp := h.wp
  have xp : 0 < i.x := by unfold NormalizedInput.x; positivity
  have v := spacing_pos hex
  have lx : log (xFactor hex) = NormalizedInput.lx hex := by
    cases hex <;> simp [xFactor,NormalizedInput.lx]
  have ba : i.b/i.x = i.bs/8000000 := by
    unfold NormalizedInput.b NormalizedInput.x
    field_simp
  have bj : i.b/(8*i.scale)=i.bs/8 := by unfold NormalizedInput.b; field_simp
  have hat (z : ℝ) : c.height hex z = z*i.ell+i.col hex := by
    unfold DiskCell.height heightRate NormalizedInput.col NormalizedInput.ell
    rw [h.A,h.b,h.jet,h.x,h.rows,lx,bj]
    rw [show i.b*log (3*i.K)/i.x=(i.b/i.x)*log (3*i.K) by ring,ba]
    ring
  have ini : c.initial hex = i.ρ hex := by
    unfold DiskCell.initial initialRate NormalizedInput.ρ
    rw [h.A,h.b,h.x,h.rows,lx,show i.b*log (4*i.K)/i.x=(i.b/i.x)*log (4*i.K) by ring,ba]
    ring
  have sig (w : ℝ) : DiskCell.logSigma hex (i.period*i.scale*w) = i.scale^2*i.σ hex w := by
    unfold DiskCell.logSigma NormalizedInput.σ NormalizedInput.e
    rw [h.period]
    field_simp
  have coeff : 2*c.A+(c.verticalDegree:ℝ)/c.x = i.cf := by
    rw [h.A,h.b,h.x,ba]; rfl
  constructor
  · unfold DiskCell.cost DiskCell.dimRate
    rw [hat,hat,ini,h.dim,h.Q,h.A,h.Z,h.b,h.x]
    unfold NormalizedInput.cost NormalizedInput.e
    field_simp
    ring
  constructor
  · unfold DiskCell.growth outerRate sigmaRate
    rw [coeff,h.outer,sig,h.A,h.b,h.x]
    unfold NormalizedInput.growth NormalizedInput.e
    have bt : i.b=i.bs*i.scale := rfl
    rw [bt]
    unfold NormalizedInput.x
    ring_nf
    field_simp
    ring
  · unfold DiskCell.common commonErrorRate sigmaRate
    rw [coeff,h.inner,sig,h.A,h.b,h.rows,h.x,lx]
    unfold NormalizedInput.common NormalizedInput.e
    have term : i.b*log (4*i.K)/i.x=i.bs*log (4*i.K)/8000000 := by
      rw [show i.b*_/i.x=i.b/i.x*log (4*i.K) by ring,ba]
      ring
    rw [add_div,term]
    field_simp
    ring


/-- The gain is exactly invariant under the simultaneous scaling of nodes and radii,
once divided by the square of the scale. -/
theorem diskV_eq (h : Realization hex c i) (w : ℝ) :
    diskV (c.I hex) (DiskCell.node hex) (i.period*i.scale*w) =
      (i.period*i.scale)^2*i.V w := by
  unfold diskV NormalizedInput.V
  rw [h.m₁,h.m₂]
  ring

theorem gain_eq (h : Realization hex c i) :
    c.gain hex = i.scale^2*i.gain := by
  have ht := h.tp
  have hp := h.wp
  have hr : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  let w := i.period*i.scale
  have wp : 0 < w := mul_pos hp ht
  have lhs : (w*i.r)/(w*(4*i.r))^2 = i.vs/w := by
    unfold NormalizedInput.vs
    field_simp
    norm_num
  have lratio : w*(4*i.r)/sqrt (w^2*i.V i.r) = 4*i.r/sqrt (i.V i.r) := by
    rw [sqrt_mul (sq_nonneg w),sqrt_sq wp.le,mul_div_mul_left _ _ wp.ne']
  unfold DiskCell.gain diskGain NormalizedInput.gain
  rw [h.inner,h.outer,h.rad,h.m₁,h.m₂,h.card,h.diskV_eq]
  simp only [show i.period*i.scale=w from rfl]
  rw [lhs,lratio]
  rw [show i.vs/w*(w*i.rad)=i.vs*i.rad by field_simp]
  rw [show i.vs/w*(w*i.centroid)=i.vs*i.centroid by field_simp]
  rw [show (i.vs/w)^2*(w^2*i.moment)=i.vs^2*i.moment by field_simp]
  ring

theorem hermite_le (h : Realization hex c i) (bound : i.Valid hex)
    (neighbours :
      let n := (c.I hex).card - 1
      (n : ℝ) / 2 * log (n / (π / latticeSpacing hex)) + n * (log (9 / 10) - 1 / 2) - 900 ≤
          certificateNeighborSum .logarithm hex n ∧
      certificateNeighborSum .reciprocal hex n ≤ n / 8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n / 64 + 400) :
    c.hermite hex ≤ i.scale^2*i.hermite hex := by
  let n := (c.I hex).card-1
  let w := i.period*i.scale
  have ht := h.tp
  have ho := h.wp
  have npos : 0 < (n:ℝ) := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : 0 < n)
  have nc : ((c.I hex).card:ℝ)=(n:ℝ)+1 := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : (c.I hex).card=n+1)
  have sn : (n:ℝ)/i.scale^2=i.n := by
    have cn : ((c.I hex).card:ℝ)/i.scale^2=i.count :=
      (div_eq_iff (pow_ne_zero 2 ht.ne')).mpr h.card
    rw [NormalizedInput.n,NormalizedInput.e,← cn]
    field_simp
    linarith only [nc]
  have n_id : (n:ℝ) = i.n*i.scale^2 := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp sn
  obtain ⟨low,s1,s2⟩ := neighbours
  let X := diskCardX (c.I hex) (DiskCell.node hex) (c.radius hex) (c.logPrefix hex)
  have xb (a : ℝ) (ap : 0 < a) : X (w*a) ≤ i.scale^2*i.X hex a := by
    have vp : 0 < i.V a := by
      unfold NormalizedInput.V
      nlinarith only [sq_pos_of_pos ap,bound.m₂.1,mul_nonneg ap.le bound.m₁.1]
    have C := cardinal_scale (t:=i.scale) (ω:=i.period) (R:=a+i.rad) npos ht ho vp
      (div_pos pi_pos (spacing_pos hex)) low
    unfold X diskCardX DiskCell.logPrefix
    change _ ≤ _
    rw [h.rad,h.diskV_eq,nc,h.period]
    rw [show (n:ℝ)+1-1=n by ring,show w*a+i.period*i.scale*i.rad=w*(a+i.rad) by dsimp [w]; ring]
    unfold NormalizedInput.X NormalizedInput.e
    rw [← sn]
    simpa only [w,mul_assoc] using C
  have rp : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  have hi := xb _ rp
  have ou := xb _ (mul_pos (by norm_num : (0:ℝ)<4) rp)
  have mx := max_le_max hi (sub_le_sub_right ou (i.scale^2*i.gain))
  rw [show i.scale^2*i.X hex (4*i.r)-i.scale^2*i.gain =
        i.scale^2*(i.X hex (4*i.r)-i.gain) by ring,
      ← mul_max_of_nonneg _ _ (sq_nonneg i.scale)] at mx
  have tail : 2*((c.I hex).card:ℝ)*c.x^2 = 2*i.count*i.scale^2*i.x*i.x := by
    rw [h.card,h.x]; ring
  unfold DiskCell.hermite
  dsimp only
  rw [h.inner,h.outer,h.gain_eq,tail,h.x]
  change max (X (w*i.r)) (X (w*(4*i.r))-_)+_+_+_ ≤ _
  unfold NormalizedInput.hermite NormalizedInput.e
  have e : i.scale^2*(1/i.scale)^2=1 := by field_simp
  have hs1 : certificateNeighborSum .reciprocal hex n ≤ i.n*i.scale^2/8+400 := by
    simpa only [← n_id] using s1
  have hs2 : certificateNeighborSum .reciprocalSquare hex n ≤ i.n*i.scale^2/64+400 := by
    simpa only [← n_id] using s2
  have cancel (a : ℝ) : i.scale^2*((1/i.scale)^2*a)=a := by rw [← mul_assoc,e,one_mul]
  rw [show log (2*i.count*i.scale^2*i.x*i.x)*(1/i.scale)^2/i.x =
    (1/i.scale)^2*(log (2*i.count*i.scale^2*i.x*i.x)/i.x) by ring]
  simp only [mul_add,cancel,mul_div_assoc']
  nlinarith only [mx,hs1,hs2,e]

end Realization

/-- The degree law satisfies the actual two disk inequalities for every admissible degree. -/
theorem uniform_budgets (hex : Bool) : Budgets hex := by
  suffices both : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
      let c := cell hex d
      c.cost hex+c.growth hex+log 3/c.x < c.gain hex ∧
      c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
        c.slope/(c.jetScale+1/1000000:ℝ) from
    ⟨fun d lo hi => (both d lo hi).1,fun d lo hi => (both d lo hi).2⟩
  intro d hd cap
  let c := cell hex d
  let i := physicalInput hex d
  have v : i.Valid hex := physical_valid hd cap
  have h : Realization hex c i := realize hd cap
  have pos := normalized_slacks v
  have tp := h.tp
  have ts := sq_pos_of_pos tp
  have ⟨co,gr,cm⟩ := h.arithmetic
  have he := h.hermite_le v (physical_neighbours hex _ (scale_bounds d _ hd cap).1)
  have e : i.scale^2*i.e^2 = 1 := by unfold NormalizedInput.e; field_simp
  have z {a : ℝ} : i.scale^2*(a*i.e^2)=a := by
    calc
      _ = a*(i.scale^2*i.e^2) := by ring
      _ = a := by rw [e,mul_one]
  have hh : c.hermite hex + log 64 ≤ i.scale^2*(i.hermite hex+log 64*i.e^2) := by
    rw [mul_add,z]; linarith only [he]
  have hz : c.V*log 64=i.scale^2*(i.Z*log 64*i.e^2) := by rw [z,h.Z]
  have hm := max_le_max hh hz.le
  rw [← mul_max_of_nonneg _ _ ts.le] at hm
  change c.cost hex+_+_ < _ ∧ c.cost hex+_+_ < _
  constructor
  · have p := mul_pos ts pos.1
    rw [h.gain_eq,gr]
    linarith only [p,co]
  · have den : 0 < 8+i.e/1000000 := by unfold NormalizedInput.e; positivity
    have p := (lt_div_iff₀ den).mpr (by linarith only [pos.2] :
      (i.cost hex+i.error hex)*(8+i.e/1000000) < (slopeFactor hex:ℝ))
    have p' := mul_lt_mul_of_pos_left p ts
    have eqn : (c.slope:ℝ)/(c.jetScale+1/1000000:ℝ) =
        i.scale^2*((slopeFactor hex:ℝ)/(8+i.e/1000000)) := by
      rw [h.slope,h.jet]
      unfold NormalizedInput.e
      have u : 0 < 8*i.scale+1/1000000 := by positivity
      have w : 0 < 8+(1/i.scale)/1000000 := by positivity
      field_simp
    rw [eqn,cm]
    unfold NormalizedInput.error at p'
    linarith only [co,hm,p']

theorem quarter_effective_analytic (theta : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi)
    (p : ℤ) (q : ℕ) (red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| :=
  quarter_effective theta primes diaz (uniform_budgets false) p q red pos high

theorem third_effective_analytic (theta : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi)
    (p : ℤ) (q : ℕ) (red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| :=
  third_effective theta primes diaz (uniform_budgets true) p q red pos high

theorem quarter_exponent_analytic (theta : DiskThetaInput false) (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent theta primes diaz (uniform_budgets false) ε he

theorem third_exponent_analytic (theta : DiskThetaInput true) (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent theta primes diaz (uniform_budgets true) ε he

end GammaMeasure.UniformLaw
