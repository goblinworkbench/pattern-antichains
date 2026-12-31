import PatternAntichains.ProfileBridge

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def factor (y : ℝ) (b : ℕ) := (1-(1-y^2)^b)/y

variable {y : ℝ} {b : ℕ}

theorem factor_succ (h : 0 < y) (b : ℕ) :
    factor y (b+1) = factor y b + y - y^2*factor y b := by
  unfold factor
  rw [pow_succ]
  field_simp
  ring

theorem factor_basic (h : 0 < y) (u : y ≤ 1) (b : ℕ) :
    0 ≤ factor y b ∧ factor y b ≤ b*y := by
  induction b with
  | zero => simp [factor]
  | succ b ih =>
    rw [factor_succ h]
    push_cast
    constructor
    · nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1-y^2) ih.1]
    nlinarith [mul_nonneg (sq_nonneg y) ih.1]

theorem factor_lower (h : 0 < y) (u : y ≤ 1) (b : ℕ) :
    b*y - (b:ℝ)*(b-1)*y^3/2 ≤ factor y b := by
  induction b with
  | zero => simp [factor]
  | succ b ih =>
    rw [factor_succ h]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (factor_basic h u b).2 (sq_nonneg y)]

theorem factor_upper (h : 0 < y) (u : y ≤ 1) (r : b*y^2 ≤ 1) :
    factor y b ≤ b*y - (b:ℝ)*(b-1)*y^3/4 := by
  induction b with
  | zero => simp [factor]
  | succ b ih =>
    push_cast at r
    have g := ih (by linarith [sq_nonneg y])
    have e : b*y/2 ≤ factor y b := by
      apply le_trans _ (factor_lower h u b)
      linarith [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (b:ℝ)*y),
        show 0 ≤ b*y^3 by positivity]
    rw [factor_succ h]
    push_cast
    linarith [mul_le_mul_of_nonneg_left e (sq_nonneg y)]

theorem label_steps (h : 2 ≤ n) :
    let y := 1/(n:ℝ)
    1-y ≤ factor y n ∧ factor y n ≤ 1-y/8 ∧
      1+y/4 ≤ factor y (n+1) ∧ factor y (n+1) ≤ 1+y := by
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  let y := 1/(n:ℝ)
  have a : 0 < y := by unfold y; positivity
  have c : y ≤ 1 := by unfold y; rw [div_le_iff₀ p]; linarith
  have r : n*y^2 ≤ 1 := by unfold y; field_simp; linarith
  refine ⟨le_trans ?_ (factor_lower a c n),(factor_upper a c r).trans ?_,
    le_trans ?_ (factor_lower a c (n+1)),(factor_basic a c (n+1)).2.trans ?_⟩
  all_goals
    dsimp [y]
    push_cast
    field_simp
    nlinarith


theorem factor_approx (h : 2 ≤ n) (a : b ≤ n+1) :
    let y := 1/(n:ℝ)
    |factor y b-b*y| ≤ 2*y := by
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  let y := 1/(n:ℝ)
  have z : 0 < y := by unfold y; positivity
  have c : y ≤ 1 := by unfold y; rw [div_le_iff₀ p]; linarith
  have v : b*y ≤ 2 := by
    unfold y
    rw [← mul_div_assoc,mul_one,div_le_iff₀ p]
    have : (b:ℝ) ≤ n+1 := by exact_mod_cast a
    linarith
  have r : (b:ℝ)*(b-1)*y^3 ≤ 4*y := by
    have s : (b*y)^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (by positivity) v _
    linarith [mul_le_mul_of_nonneg_right s z.le,show 0 ≤ b*y^3 by positivity]
  change |factor y b-b*y| ≤ 2*y
  rw [abs_le]
  constructor <;> linarith [factor_lower z c b,(factor_basic z c b).2]

theorem factor_share (h : 2 ≤ n) (a : b ≤ n+1)
    {w d : ℝ} (hw : 0 ≤ w) (u : w ≤ 1) (r : |(b:ℝ)-(n+1)*w| ≤ d) :
    let y := 1/(n:ℝ)
    |factor y b-w| ≤ (d+3)*y := by
  let y := 1/(n:ℝ)
  have v : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have z : 0 < y := by unfold y; positivity
  have e : (n:ℝ)*y = 1 := by unfold y; field_simp
  have g : |factor y b-b*y| ≤ 2*y := factor_approx h a
  have s := mul_le_mul_of_nonneg_right r z.le
  rw [← abs_of_pos z,← abs_mul] at s
  rw [abs_of_pos z] at s
  rw [abs_le] at g s
  change |factor y b-w| ≤ (d+3)*y
  rw [abs_le]
  constructor <;> linarith [congrArg (fun x : ℝ => x*w) e,
    mul_nonneg hw z.le,mul_le_mul_of_nonneg_right u z.le]

end
end Patterns.Array
