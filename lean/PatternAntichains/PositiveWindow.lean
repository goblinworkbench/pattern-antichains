import PatternAntichains.WindowFloor

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def pointWeight (l : ℕ) (z : ℝ) := (1/2:ℝ)^l * exp (-(z^2)/2)
def floorWeight (l : ℕ) (x y : ℝ) := min (pointWeight l x) (pointWeight l y)/2
def allowance (l : ℕ) (x y : ℝ) := (y-x)*floorWeight l x y/8

theorem allowance_pos {x y : ℝ} (h : x < y) : 0 < allowance l x y := by
  have := sub_pos.mpr h
  unfold allowance floorWeight pointWeight
  positivity

theorem cut_weight (A : Word l) (x : ℝ) :
    Tendsto (fun n => bin (n-l) (cut n x-A.card)/central n)
      atTop (𝓝 (pointWeight l x)) :=
  word_ratio (N := fun i => i) (K := fun i => cut i x) tendsto_id (cut_score x)
    ((card_le_univ A).trans_eq (Fintype.card_fin _))

theorem cut_inside (z : ℝ) (l : ℕ) : ∀ᶠ n in atTop, l ≤ cut n z ∧ cut n z+l ≤ n :=
  interior (N := fun i => i) (K := fun i => cut i z) tendsto_id (cut_score z) l

/-- Explicit positive probability for every nondegenerate fixed window.
The normalization is the full cube, including the cost of fixing the word. -/
theorem window_positive (A : Word l) {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, allowance l x y * 2^n ≤ binMass n A (Icc (cut n x) (cut n y)) := by
  have e : 0 < floorWeight l x y := by unfold floorWeight pointWeight; positivity
  have d : 0 < y-x := sub_pos.mpr h
  have lo : floorWeight l x y < pointWeight l x := by
    linarith [min_le_left (pointWeight l x) (pointWeight l y),
      show 2*floorWeight l x y = min (pointWeight l x) (pointWeight l y) by unfold floorWeight; ring]
  have hi : floorWeight l x y < pointWeight l y := by
    linarith [min_le_right (pointWeight l x) (pointWeight l y),
      show 2*floorWeight l x y = min (pointWeight l x) (pointWeight l y) by unfold floorWeight; ring]
  have t := roots_grow (N := fun i => i) tendsto_id
  filter_upwards [eventually_gt_atTop 0,(cut_weight A x).eventually_const_lt lo,
    (cut_weight A y).eventually_const_lt hi,t.eventually (eventually_ge_atTop (-x)),
    t.eventually (eventually_ge_atTop (-y)),cut_inside x A.card,cut_inside y l]
    with n p a b f g j k
  have c := central_pos n
  apply le_trans _ (window_floor A j.1 (cut_mono n h.le) (by omega)
    ((lt_div_iff₀ c).mp a).le ((lt_div_iff₀ c).mp b).le)
  calc
    _ ≤ allowance l x y * (4*sqrt n * central n) :=
      mul_le_mul_of_nonneg_left (central_lower p) (allowance_pos h).le
    _ = (y-x)*sqrt n * (floorWeight l x y*central n/2) := by unfold allowance; ring
    _ ≤ 2*((cut n y:ℝ)-cut n x+1)*(floorWeight l x y*central n/2) :=
      mul_le_mul_of_nonneg_right (cut_gap f g) (by positivity)
    _ = _ := by ring


end
end Patterns.Array
