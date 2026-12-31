import PatternAntichains.MenuBridge

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem log_step {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (u : 0 < x) (v : 0 < y) (h : a * x = b * y) :
    -(x-y)/y ≤ log a - log b ∧ log a - log b ≤ -(x-y)/x := by
  have f : log a-log b = log y-log x := by
    have e := congrArg log h
    rw [Real.log_mul ha.ne' u.ne',Real.log_mul hb.ne' v.ne'] at e
    linarith
  rw [f]
  have t := Real.log_le_sub_one_of_pos (div_pos u v)
  have r := Real.log_le_sub_one_of_pos (div_pos v u)
  rw [Real.log_div u.ne' v.ne'] at t
  rw [Real.log_div v.ne' u.ne'] at r
  rw [show -(x-y)/y = -(x/y-1) by field_simp,
    show -(x-y)/x = y/x-1 by field_simp; ring]
  constructor <;> linarith

theorem log_bin_step (h : k < m) (b : m < n/2) :
    -(2*(k:ℝ)+1)/((n/2:ℕ)- (m:ℝ)) ≤
      log (bin n (n/2+(k+1))) - log (bin n (n/2+k)) ∧
    log (bin n (n/2+(k+1))) - log (bin n (n/2+k)) ≤
      -(2*(k:ℝ))/((n/2:ℕ)+(m:ℝ)) := by
  have r : 0 < ((n/2:ℕ):ℝ) - m := sub_pos.mpr (by exact_mod_cast b)
  have y : 0 < ((n-(n/2+k):ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-(n/2+k))
  obtain ⟨u,v⟩ := log_step (bin_pos (by omega : n/2+k+1 ≤ n)) (bin_pos (by omega))
    (by positivity) y (bin_step n (n/2+k))
  have p : ((n/2:ℕ):ℝ) - m ≤ ((n-(n/2+k):ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : n/2 ≤ n-(n/2+k)+m)
  have q : ((n/2+k:ℕ):ℝ)+1 ≤ ((n/2:ℕ):ℝ)+m := by
    exact_mod_cast (by omega : n/2+k+1 ≤ n/2+m)
  rw [Nat.add_assoc] at u v
  constructor
  · apply le_trans _ u
    rw [neg_div,neg_div,neg_le_neg_iff]
    apply div_le_div₀ (by positivity) _ r p
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : n/2+k+1 ≤ 2*k+1+(n-(n/2+k)))
  · apply v.trans
    rw [neg_div,neg_div,neg_le_neg_iff]
    have z : 2*(k:ℝ) ≤ ((n/2+k:ℕ):ℝ)+1-((n-(n/2+k):ℕ):ℝ) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (by omega : 2*k+(n-(n/2+k)) ≤ n/2+k+1)
    exact div_le_div₀ (le_trans (by positivity) z) z (by positivity) q



theorem log_bin_bounds (b : m < n/2) (h : k ≤ m) :
    -(k:ℝ)^2 / ((n/2:ℕ)-(m:ℝ)) ≤ log (bin n (n/2+k)) - log (central n) ∧
    log (bin n (n/2+k)) - log (central n) ≤
      -((k:ℝ)^2-k)/((n/2:ℕ)+(m:ℝ)) := by
  induction k with
  | zero => simp [central]
  | succ k ih =>
    obtain ⟨r,s⟩ := ih (by omega)
    obtain ⟨u,v⟩ := log_bin_step (n := n) h b
    push_cast
    constructor
    · simp only [div_eq_mul_inv] at r u ⊢
      linarith
    · simp only [div_eq_mul_inv] at s v ⊢
      linarith

def radius (n k : ℕ) := max k (n-k) - n/2

theorem bin_radius (h : k ≤ n) : bin n k = bin n (n/2 + radius n k) := by
  unfold radius bin
  rw [Nat.add_sub_of_le (by omega : n/2 ≤ max k (n-k))]
  rcases le_total k (n-k) with u|u
  · rw [max_eq_right u,Nat.choose_symm h]
  rw [max_eq_left u]

theorem radius_abs (h : k ≤ n) :
    |2*(k:ℝ)-n| ≤ 2*(radius n k:ℝ) ∧
    2*(radius n k:ℝ) ≤ |2*(k:ℝ)-n|+1 := by
  unfold radius
  rw [Nat.cast_sub (by omega : n/2 ≤ max k (n-k)),Nat.cast_max,Nat.cast_sub h]
  have d : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : 2*(n/2) ≤ n)
  have e : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
  rcases le_total (k:ℝ) (n-k) with u|u
  · rw [max_eq_right u,abs_of_nonpos (by linarith)]
    constructor <;> linarith
  rw [max_eq_left u,abs_of_nonneg (by linarith)]
  constructor <;> linarith

end
end Patterns.Array
