import PatternAntichains.Far
import PatternAntichains.Matching

/-! §6.5 with the actual finite law of the matching graph. In the application
y = 1/p, where p is the site density. The functions p and q below are the
left and right agreement probabilities, not the site density. -/
namespace Patterns.Far
open Finset Agreement Matching
open Real (exp)
noncomputable section

abbrev Pair (C V : Type*) := Finset (C × V) × Finset (C × V)
abbrev Sample (C V : Type*) := Pair C V × Graph C V

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {p q : C × V → ℝ} {β y m : ℝ}

def joint (p q : C × V → ℝ) (x : Sample C V) := law univ univ p q x.1 * prob x.2

def rough (β y : ℝ) (x : Sample C V) :=
  exp (β * (x.1.2.card + (x.1.1.card : ℝ))) * y ^ edges x.1.2 x.1.1 x.2

theorem law_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (e : Pair C V) : 0 ≤ law univ univ p q e :=
  mul_nonneg (mass_nonneg (fun i _ => hq i) (mem_powerset.mpr (subset_univ _)))
    (mass_nonneg (fun i _ => hp i) (mem_powerset.mpr (subset_univ _)))

theorem law_sum (p q : C × V → ℝ) : ∑ e : Pair C V, law univ univ p q e = 1 := by
  rw [Fintype.sum_prod_type]
  have hs (w : C × V → ℝ) : ∑ a, mass univ w a = 1 := by
    simpa only [powerset_univ] using mass_sum univ w
  simp only [law, ← mul_sum, hs, mul_one]

theorem joint_sum (p q : C × V → ℝ) : ∑ x : Sample C V, joint p q x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum, prob_sum, mul_one, law_sum]

variable [Nonempty V]

/-- Step 3, the graph average at a fixed agreement pair. -/
theorem average (β : ℝ) (hy : 1 ≤ y) (e : Pair C V) :
    (∑ g : Graph C V, prob g * rough β y (e,g)) ≤
      majorant β ((y-1)/Fintype.card V) e.2.card e.1.card := by
  unfold rough majorant
  rw [Real.exp_add]
  simp only [mul_left_comm (prob _), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (graph_mgf e.2 e.1 hy) (Real.exp_pos _).le

/-- Cost of a label exception from the matching model itself. -/
theorem label_exception (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hy : 1 ≤ y)
    (hs : slope β ((y-1)/Fintype.card V) (rate univ p) ≤ 3)
    (E : Finset (Pair C V)) (hE : ∀ e ∈ E, (y-1)/Fintype.card V * e.1.card ≤ 1) :
    (∑ x ∈ E ×ˢ (univ : Finset (Graph C V)), joint p q x * rough β y x)^2 ≤
      (∑ e ∈ E, law univ univ p q e) *
        bound β ((y-1)/Fintype.card V) (rate univ p) (rate univ q) := by
  rw [sum_product]
  simp only [joint, mul_assoc, ← mul_sum]
  have hz : 0 ≤ (y-1)/Fintype.card V := div_nonneg (sub_nonneg.mpr hy) (by positivity)
  refine exceptional (fun i _ => hp i) (fun j _ => hq j) hb hb' hz hs E ?_ _ ?_
  · intro e he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hE e he⟩,
      mem_powerset.mpr (subset_univ _)⟩
  · intro e _
    refine ⟨sum_nonneg fun g _ => mul_nonneg (prob_nonneg g) ?_, average β hy e⟩
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hy) _)

/-- The exponent for the moderate square. Take m = 2h/D. -/
def moderateBound (β y n m : ℝ) := exp (4*β*m + (y^2-1)/n*m*m)

theorem square_average (hb : 0 ≤ β) (hy : 1 ≤ y) {e : Pair C V}
    (hr : e.1.card ≤ m) (hl : e.2.card ≤ m) :
    (∑ g : Graph C V, prob g * (rough β y (e,g))^2) ≤
      moderateBound β y (Fintype.card V) m := by
  have hy' : 1 ≤ y^2 := one_le_pow₀ hy
  have hz : 0 ≤ (y^2-1)/Fintype.card V := div_nonneg (sub_nonneg.mpr hy') (by positivity)
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans hl
  have h := average (2*β) hy' e
  have hs (g : Graph C V) : (rough β y (e,g))^2 = rough (2*β) (y^2) (e,g) := by
    unfold rough
    rw [mul_pow, pow_right_comm y, sq (exp _), ← Real.exp_add]
    ring_nf
  simp_rw [hs]
  apply h.trans
  apply Real.exp_le_exp.mpr
  apply add_le_add
  · have k := mul_le_mul_of_nonneg_left (add_le_add hl hr) (show 0 ≤ 2*β by positivity)
    linarith
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hl hz) hr (by positivity) (by positivity)

def moderate (C V : Type*) [Fintype C] [Fintype V] (m : ℝ) : Finset (Pair C V) :=
  univ.filter fun e => (e.1.card : ℝ) ≤ m ∧ (e.2.card : ℝ) ≤ m

/-- Step 5. Bound the square of the rough weight itself before averaging. -/
theorem moderate_square (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hb : 0 ≤ β) (hy : 1 ≤ y) (m : ℝ) :
    (∑ x ∈ moderate C V m ×ˢ (univ : Finset (Graph C V)), joint p q x * (rough β y x)^2) ≤
      moderateBound β y (Fintype.card V) m := by
  let K := moderateBound β y (Fintype.card V) m
  rw [sum_product]
  calc
    _ ≤ ∑ e ∈ moderate C V m, law univ univ p q e * K := by
      apply sum_le_sum
      intro e he
      obtain ⟨hr, hl⟩ := (mem_filter.mp he).2
      simp only [joint, mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (square_average hb hy hr hl) (law_nonneg hp hq _)
    _ ≤ ∑ e, law univ univ p q e * K :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun e _ _ => mul_nonneg (law_nonneg hp hq _) (Real.exp_pos _).le)
    _ = _ := by rw [← sum_mul, law_sum, one_mul]

/-- Step 5. E can depend on the graph. No independence from E is assumed. -/
theorem graph_exception (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hb : 0 ≤ β) (hy : 1 ≤ y) (E : Finset (Sample C V))
    (hE : ∀ x ∈ E, (x.1.1.card : ℝ) ≤ m ∧ (x.1.2.card : ℝ) ≤ m) :
    (∑ x ∈ E, joint p q x * rough β y x)^2 ≤
      (∑ x ∈ E, joint p q x) * moderateBound β y (Fintype.card V) m := by
  apply discard _ _ (moderate_square hp hq hb hy m)
  · exact fun x _ => mul_nonneg (law_nonneg hp hq _) (prob_nonneg _)
  · exact fun x hx => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hE x hx⟩, mem_univ _⟩

end
end Patterns.Far
