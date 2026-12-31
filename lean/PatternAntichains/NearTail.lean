import PatternAntichains.NearLayer
import PatternAntichains.ExpTail

/-! A single geometric tail for every nonempty disagreement layer.
Use a cubic tilt up to h′, then use the untilted exponential graph MGF. -/
namespace Patterns.Trial
open Finset Matching
open Real (exp)
noncomputable section

def thirdRoot (x : ℝ) := x ^ ((↑(3:ℕ) : ℝ)⁻¹)

theorem thirdRoot_cube {x : ℝ} (hx : 0 ≤ x) : thirdRoot x ^ 3 = x :=
  Real.rpow_inv_natCast_pow hx (by decide)

theorem thirdRoot_pos {x : ℝ} (hx : 0 < x) : 0 < thirdRoot x :=
  Real.rpow_pos_of_pos hx _

variable {c K : ℝ} (w : Paper c K)

def Paper.shortBase := exp 1 * 2 * (w.x^2*w.A.q) * exp (w.A.p⁻¹/4) * thirdRoot (w.α*w.r)
def Paper.longBase := exp 1 * 2 * (w.x^2*w.A.q) * (exp (w.u*w.d/4) * w.r)
def Paper.nearBase := w.shortBase + w.longBase
def Paper.term (U : Parts (w.C × w.V)) :=
  (w.x*w.A.q)^distance U * nearKernel w.C w.V w.A.p U

theorem Paper.short_pos : 0 < w.shortBase := by
  have := w.A.q_pos
  have := w.x_pos
  have := thirdRoot_pos (mul_pos w.α_pos w.r_pos)
  unfold Paper.shortBase
  positivity

theorem Paper.long_pos : 0 < w.longBase := by
  have := w.A.q_pos
  have := w.x_pos
  have := w.r_pos
  unfold Paper.longBase
  positivity

/-- The gain from the tilt absorbs the counting factor, with an extra
1/k after cubing. Dropping that factor gives a bound uniform in k. -/
theorem Paper.cubic_gain {k t : ℝ} (hk : 1 ≤ k) (ht : 0 < t) (eq : t^3 = w.v/k) :
    w.T / k / t^2 ≤ thirdRoot (w.α*w.r) := by
  have pk := zero_lt_one.trans_le hk
  have ph := mul_pos w.α_pos w.r_pos
  have := w.T_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (thirdRoot_pos ph).le
    (by decide : 3 ≠ 0)).mp
  rw [thirdRoot_cube ph.le]
  refine le_trans (le_of_eq ?_) (div_le_self ph.le hk)
  rw [div_pow,div_pow,← pow_mul,mul_comm 2 3,pow_mul,eq,w.α_eq,w.T_eq]
  have := w.v_pos
  field_simp

theorem Paper.short_layer (S : Finset (Parts (w.C × w.V))) (k : ℕ)
    (hk : 1 ≤ (k:ℝ)) (small : k ≤ w.v) :
    (∑ U ∈ S with distance U = k, w.term U) ≤ w.shortBase^k := by
  have kp := zero_lt_one.trans_le hk
  let t := thirdRoot (w.v / k)
  have ht : 1 ≤ t := Real.one_le_rpow ((one_le_div kp).mpr small) (by positivity)
  have pt := zero_lt_one.trans_le ht
  have ht3 : t^3 = w.v/k := thirdRoot_cube (div_nonneg w.v_pos.le kp.le)
  let b := w.x*w.A.q*(exp (w.A.p⁻¹/4)/t^2)
  have px := w.x_pos
  have pq := w.A.q_pos
  have pb : 0 ≤ b := by unfold b; positivity
  refine (layer_le S k kp w.h_pos w.term pb ?_).trans ?_
  · intro U hU
    have h : (w.A.p⁻¹*t^3-1)*distance U/4 ≤ w.A.p⁻¹/4*w.v := by
      rw [ht3,hU,sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ kp.ne']
      linarith
    unfold b Paper.term
    rw [mul_pow (w.x*w.A.q) _ k,← hU]
    exact mul_le_mul_of_nonneg_left (kernel_power U w.A.pos w.A.lt ht h) (by positivity)
  · refine pow_le_pow_left₀ (by have := w.h_pos; positivity) ?_ k
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w.cubic_gain hk pt ht3)
      (by positivity : 0 ≤ exp 1 * 2 * (w.x^2*w.A.q) * exp (w.A.p⁻¹/4)))
    change exp 1*(2*w.h/k)*(w.x*w.A.q*(exp (w.A.p⁻¹/4)/t^2)) =
      exp 1 * 2 * (w.x^2*w.A.q) * exp (w.A.p⁻¹/4) * (w.h/w.x/k/t^2)
    field_simp

theorem Paper.long_layer (S : Finset (Parts (w.C × w.V))) (k : ℕ)
    (large : w.v ≤ k) (top : k ≤ w.h) :
    (∑ U ∈ S with distance U = k, w.term U) ≤ w.longBase^k := by
  have kp := w.v_pos.trans_le large
  have px := w.x_pos
  have pq := w.A.q_pos
  let b := w.x*w.A.q*exp (w.u*w.d/4)
  have pb : 0 ≤ b := by unfold b; positivity
  refine (layer_le S k kp w.h_pos w.term pb ?_).trans ?_
  · intro U hU
    have h : (w.A.p⁻¹*1^3-1)*distance U/4 ≤ w.u*w.d/4*w.v := by
      rw [one_pow,mul_one,hU]
      change w.u*k/4 ≤ _
      have m := mul_le_mul_of_nonneg_left top w.u_pos.le
      rw [w.h_eq] at m
      linarith
    have u := kernel_power U w.A.pos w.A.lt (le_refl (1:ℝ)) h
    rw [one_pow,div_one] at u
    unfold b Paper.term
    rw [mul_pow (w.x*w.A.q) _ k,← hU]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  · refine pow_le_pow_left₀ (by have := w.h_pos; positivity) ?_ k
    have h : 2*w.h/k ≤ 2*w.d := by
      rw [div_le_iff₀ kp,w.h_eq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left large (by have := w.d_pos; positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      pb).trans_eq ?_
    unfold b Paper.longBase Paper.r
    field_simp

theorem Paper.layer (k : ℕ) (hk : k ∈ Icc 1 (Fintype.card (w.C × w.V))) :
    (∑ U ∈ nearSets (w.C × w.V) with distance U = k, w.term U) ≤ w.nearBase^k := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  rcases le_total (k:ℝ) w.v with h|h
  · exact (w.short_layer _ k (by exact_mod_cast h₁) h).trans
      (pow_le_pow_left₀ w.short_pos.le (le_add_of_nonneg_right w.long_pos.le) k)
  · exact (w.long_layer _ k h (Nat.cast_le.mpr h₂)).trans
      (pow_le_pow_left₀ w.long_pos.le (le_add_of_nonneg_left w.short_pos.le) k)

end
end Patterns.Trial
