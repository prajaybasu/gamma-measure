module
public import GammaRawRank

/-! The floor and ceiling choices used to instantiate the interpolation matrix
for every real height above the row threshold. -/
@[expose] public noncomputable section
namespace GammaMeasure

def initialOrder (τ H : ℝ) : ℕ := ⌈τ*H⌉₊
def horizontalDegree (R : ℝ) (M b t : ℕ) : ℕ := ⌈R*M*t/(b+1)⌉₊
def finalOrder (M a b : ℕ) : ℕ := (4*a*b+3*b)/M+1

theorem row_rank_cutoff {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    4*a*b+3*b < M*finalOrder M a b := by
  have h := Nat.mod_lt (4*a*b+3*b) hM
  have id := Nat.div_add_mod (4*a*b+3*b) M
  unfold finalOrder; rw [Nat.mul_add,Nat.mul_one]; omega

theorem row_capacity (R : ℝ) (M b t : ℕ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) (ht : 0 < t) :
    let a := horizontalDegree R M b t
    R*M*t < ((a+1)*(b+1):ℕ) ∧ M*t < (a+1)*(b+1) ∧ t < finalOrder M a b := by
  intro a
  have hb : 0 < (b:ℝ)+1 := by positivity
  have ca := (div_le_iff₀ hb).mp (Nat.le_ceil (R*M*t/(b+1)))
  change R*M*t ≤ (a:ℝ)*(b+1) at ca
  have mt : (M:ℝ)*t < R*M*t := by
    nlinarith [mul_pos (sub_pos.mpr hR) (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr ht))]
  have cap : R*M*t < ((a+1)*(b+1):ℕ) := by push_cast; nlinarith
  refine ⟨cap,?_,?_⟩
  · exact_mod_cast (mt.trans cap : (M:ℝ)*t < ((a+1)*(b+1):ℕ))
  · have lb : 1≤b := hM.trans_le hm
    have upper : M*t ≤ a*(b+1) := by exact_mod_cast (mt.le.trans ca)
    have f := row_rank_cutoff hM a b
    have : a*(b+1) ≤ 4*a*b+3*b := by nlinarith [Nat.mul_le_mul_left a lb]
    exact (Nat.mul_lt_mul_left hM).mp (upper.trans_lt (this.trans_lt f))

theorem row_rounding (H H₀ τ R : ℝ) (M b : ℕ)
    (h₀ : 0 < H₀) (hh : H₀ ≤ H) (hτ : 0 < τ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) :
    let t := initialOrder τ H
    let a := horizontalDegree R M b t
    let T := finalOrder M a b
    let Tmin := τ*H₀
    let abar := R*M/(b+1)+1/Tmin
    Tmin ≤ t ∧ (t:ℝ) ≤ (τ+1/H₀)*H ∧ (a:ℝ) ≤ abar*t ∧
      (T:ℝ) ≤ ((4*abar*b+3*b/Tmin)/M+1/Tmin)*t ∧
      ((M*t:ℕ):ℝ)/(((a+1)*(b+1):ℕ)-(M*t:ℕ):ℝ) ≤ 1/(R-1) := by
  intro t a T Tmin abar
  have hp := h₀.trans_le hh
  have tpos : 0<Tmin := mul_pos hτ h₀
  have th : τ*H≤(t:ℝ) := Nat.le_ceil _
  have tl : Tmin ≤ t := (mul_le_mul_of_nonneg_left hh hτ.le).trans th
  have tu : (t:ℝ) < τ*H+1 := Nat.ceil_lt_add_one (mul_nonneg hτ.le hp.le)
  have hra : 0≤R := le_trans zero_le_one hR.le
  have av := Nat.ceil_lt_add_one (show 0≤R*M*t/(b+1) by positivity)
  change (a:ℝ)<R*M*t/(b+1)+1 at av
  have one : 1 ≤ 1/Tmin*t := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ tpos).mpr (by linarith)
  have af : (a:ℝ)≤abar*t := by
    dsimp only [abar]; rw [add_mul]; linarith only [av,one,show R*M*t/(b+1)=R*M/(b+1)*t by ring]
  have mpos : 0<(M:ℝ) := by exact_mod_cast hM
  have hti : 0<t := by exact_mod_cast tpos.trans_le tl
  obtain ⟨cap,cap',_⟩ := row_capacity R M b t hR hM hm hti
  change R*M*t < ((a+1)*(b+1):ℕ) at cap
  change M*t < (a+1)*(b+1) at cap'
  refine ⟨tl,?_,af,?_,?_⟩
  · rw [add_mul,div_mul_eq_mul_div]
    linarith only [tu,show 1≤1*H/H₀ by rw [one_mul]; exact (one_le_div h₀).mpr hh]
  · have de := Nat.div_mul_le_self (4*a*b+3*b) M
    have dreal : ((T:ℝ)-1)*M ≤ 4*(a:ℝ)*b+3*b := by
      dsimp only [T,finalOrder]; push_cast; simp only [add_sub_cancel_right]; exact_mod_cast de
    have bpos : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
    have x := mul_le_mul_of_nonneg_right af (mul_nonneg (by norm_num : (0:ℝ)≤4) bpos)
    have y := mul_le_mul_of_nonneg_right one (mul_nonneg (by norm_num : (0:ℝ)≤3) bpos)
    rw [add_mul,div_mul_eq_mul_div]
    apply (mul_le_mul_iff_left₀ mpos).mp
    rw [add_mul,div_mul_cancel₀ _ mpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right one mpos.le,
      show 3*(b:ℝ)/Tmin*t=1/Tmin*t*(3*b) by ring]
  · have dc : (0:ℝ) < ((a+1)*(b+1):ℕ) - ((M*t:ℕ):ℝ) := by
      exact_mod_cast (sub_pos.mpr (show ((M*t:ℕ):ℤ) < ((a+1)*(b+1):ℕ) by exact_mod_cast cap'))
    rw [div_le_div_iff₀ dc (sub_pos.mpr hR),one_mul]
    push_cast at *; nlinarith only [cap]

end GammaMeasure
