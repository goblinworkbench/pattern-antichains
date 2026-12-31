import PatternAntichains.SharpMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-! The parameter family of §6.1. The classes and their vertices may vary
along the sequence. Neither the availability sets nor the graph are fixed. -/
namespace Patterns.Trial
open Finset Filter Topology
open Real (exp log)
noncomputable section

structure Paper (c K : ℝ) where
  C : Type
  V : Type
  [fc : Fintype C]
  [fv : Fintype V]
  [dc : DecidableEq C]
  [dv : DecidableEq V]
  [nv : Nonempty V]
  D : ℕ
  k : ℕ
  size : D = 2^k + 1
  degree : Fintype.card C = 2*k
  A : Experiment C V D
  window : (D : ℝ)^2 * |A.p - 1/2| ≤ K
  hub : C × V
  left : ∀ i, D ≤ (A.left.labels i).card + 1
  right : ∀ i, i ≠ hub → D ≤ (A.right.labels i).card + 1
  special : c * D ≤ (A.right.labels hub).card

attribute [instance] Paper.fc Paper.fv Paper.dc Paper.dv Paper.nv
variable {c K a : ℝ} (w : Paper c K)

def Paper.x : ℝ := w.D
def Paper.d : ℝ := Fintype.card w.C
def Paper.v : ℝ := Fintype.card w.V
def Paper.h : ℝ := Fintype.card (w.C × w.V)
def Paper.r := w.d / w.x
def Paper.T := w.h / w.x
def Paper.α := w.h * w.d / w.x^2
def Paper.t := 3 * w.α / 8
def Paper.M := w.A.correctedMass w.t
def Paper.u := w.A.p⁻¹ - 1
def Paper.z := w.u / w.v
def Paper.m := 2*w.T
def Paper.L := ∑ i, w.A.P.collision i
def Paper.R := ∑ i, w.A.Q.collision i
def Paper.δ := (2 + c⁻¹) / w.A.tilt / w.x

theorem Paper.x_eq : w.x = 2^w.k + 1 := by simp [Paper.x,w.size]
theorem Paper.d_eq : w.d = 2*w.k := by simp [Paper.d,w.degree]
theorem Paper.h_eq : w.h = w.d*w.v := by simp [Paper.h, Paper.d, Paper.v]
theorem Paper.x_gt : 1 < w.x := by rw [w.x_eq]; exact lt_add_of_pos_left _ (by positivity)
theorem Paper.x_pos : 0 < w.x := lt_trans zero_lt_one w.x_gt
theorem Paper.d_pos : 0 < w.d := Nat.cast_pos.mpr w.A.degree
theorem Paper.v_pos : 0 < w.v := Nat.cast_pos.mpr Fintype.card_pos
theorem Paper.h_pos : 0 < w.h := w.h_eq.symm ▸ mul_pos w.d_pos w.v_pos
theorem Paper.T_pos : 0 < w.T := div_pos w.h_pos w.x_pos
theorem Paper.r_pos : 0 < w.r := div_pos w.d_pos w.x_pos
theorem Paper.α_pos : 0 < w.α := div_pos (mul_pos w.h_pos w.d_pos) (pow_pos w.x_pos _)
theorem Paper.α_eq : w.α = w.T*w.r := by unfold Paper.α Paper.T Paper.r; ring
theorem Paper.zT : w.z*w.T = w.u*w.r := by
  unfold Paper.z Paper.T Paper.r
  rw [w.h_eq]
  have := w.v_pos
  field_simp

theorem Paper.scale : w.A.M₁ = w.M * exp (3*w.α/8) := by
  change _ = w.A.M₁ * exp (-w.t) * exp w.t
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Along a subsequence with convergent edge density. No convergence of
the individual label laws, the hub, or the centered first moment is assumed. -/
structure Reg (s : ℕ → Paper c K) (a : ℝ) : Prop where
  hc : 0 < c
  ha : 0 < a
  grow : Tendsto (fun n => (s n).k) atTop atTop
  alpha : Tendsto (fun n => (s n).α) atTop (𝓝 a)

variable {s : ℕ → Paper c K} (l : Reg s a)
include l

theorem Reg.degree : ∀ᶠ n in atTop, 3 ≤ Fintype.card (s n).C := by
  filter_upwards [l.grow.eventually (eventually_ge_atTop 2)] with n hn
  rw [(s n).degree]
  omega

theorem Reg.d_inf : Tendsto (fun n => (s n).d) atTop atTop := by
  simp_rw [Paper.d_eq]
  exact (tendsto_natCast_atTop_atTop.comp l.grow).const_mul_atTop (by norm_num)

theorem Reg.x_inf : Tendsto (fun n => (s n).x) atTop atTop := by
  simp_rw [Paper.x_eq]
  exact tendsto_atTop_add_const_right _ _
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp l.grow)

theorem Reg.dx (j : ℕ) : Tendsto (fun n => (s n).d^j / (s n).x) atTop (𝓝 0) := by
  have b := (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1:ℝ) < 2)).comp l.grow
  have h := b.const_mul ((2:ℝ)^j)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro n
    exact div_nonneg (pow_nonneg (s n).d_pos.le _) (s n).x_pos.le
  intro n
  simp only [Paper.d_eq, Paper.x_eq, mul_pow, Function.comp_apply, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem Reg.r_zero : Tendsto (fun n => (s n).r) atTop (𝓝 0) := by
  simpa only [Paper.r,pow_one] using l.dx 1

theorem Reg.T_inf : Tendsto (fun n => (s n).T) atTop atTop := by
  have b : Tendsto (fun n => (s n).r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨l.r_zero,Eventually.of_forall fun n => (s n).r_pos⟩
  have h := l.alpha.pos_mul_atTop l.ha (tendsto_inv_nhdsGT_zero.comp b)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Paper.α_eq, mul_inv_cancel_right₀ (s n).r_pos.ne']

theorem Reg.h_inf : Tendsto (fun n => (s n).h) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) l.T_inf
  exact div_le_self (s n).h_pos.le (s n).x_gt.le

end
end Patterns.Trial
