import PatternAntichains.Optimize
import Mathlib.Data.Nat.Choose.Central

namespace Patterns
open Filter
open scoped Topology
noncomputable section

/-- An elementary central binomial estimate avoiding Stirling's formula. -/
private theorem even_square (m : ℕ) :
    (16 : ℝ)^m ≤ (4*(m : ℝ)+1) * (m.centralBinom : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) =
        2*(2*(m : ℝ)+1)*(m.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [pow_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m : ℝ)+1)^2)
    calc
      _ ≤ ((m : ℝ)+1)^2 * (((4*(m : ℝ)+1) * (m.centralBinom : ℝ)^2)*16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (by norm_num)) (by positivity)
      _ ≤ (4*((m : ℝ)+1)+1) * (((m : ℝ)+1) * ((m+1).centralBinom : ℝ))^2 := by
        rw [h]
        linarith only [sq_nonneg (m.centralBinom : ℝ)]
      _ = _ := by ring

private theorem central_square (n : ℕ) :
    (4 : ℝ)^n ≤ 8*((n : ℝ)+1) * central n ^ 2 := by
  let m := n/2
  have hlo : 2*m ≤ n := by unfold m; omega
  have hhi : n ≤ 2*m+1 := by unfold m; omega
  have hb : (m.centralBinom : ℝ) ≤ central n :=
    Nat.cast_le.mpr (Nat.choose_le_choose m hlo)
  have hm : 2*(m : ℝ) ≤ n := by exact_mod_cast hlo
  calc
    _ ≤ (4 : ℝ)^(2*m+1) := pow_le_pow_right₀ (by norm_num) hhi
    _ = 4*(16 : ℝ)^m := by rw [pow_succ,pow_mul]; norm_num; ring
    _ ≤ 4*((4*(m : ℝ)+1) * (m.centralBinom : ℝ)^2) := by
      exact mul_le_mul_of_nonneg_left (even_square m) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hb 2)
        (by positivity) (by positivity)

theorem error_rate (n : ℕ) : error n ≤ Real.sqrt (32 / ((n : ℝ)+1)) := by
  apply Real.le_sqrt_of_sq_le
  have hc := central_pos n
  unfold error
  rw [div_pow,pow_succ (2 : ℝ) n, mul_pow,← pow_mul,mul_comm n, pow_mul,
      show (2 : ℝ)^2 = 4 by norm_num]
  field_simp
  linarith only [central_square n]

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu := (h.const_div_atTop 32).sqrt
  rw [Real.sqrt_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu _ error_rate
  intro n
  have := central_pos n
  change 0 ≤ error n
  unfold error
  positivity

theorem uniform_gain {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ π : Pattern, π.len = n → σ ≤ π →
      ((width σ π : ℝ) - largest σ π) / central n ≤ 1 / Real.exp 1 + δ := by
  filter_upwards [error_limit.eventually_lt_const hδ] with n hn σ π he hs
  subst n
  exact (deficit_bound hs).trans (add_le_add le_rfl hn.le)

theorem uniform_restricted_gain {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ π : Pattern, π.len = n → σ ≤ π → ∀ r : ℕ, 2 ≤ r →
      ((widthAtMost σ π r : ℝ) - largest σ π) / central n ≤ (1-1/(r : ℝ))^r + δ := by
  filter_upwards [error_limit.eventually_lt_const hδ] with n hn σ π he hs r hr
  subst n
  exact (restricted_deficit_bound hs hr).trans (add_le_add le_rfl hn.le)
