import PatternAntichains.Draws
import PatternAntichains.Exceptions

/-! Finite control of the entire exceptional contribution in §6.5, Steps 2–5. -/
namespace Patterns.Far
open Finset Matching Agreement
open scoped Classical
open Real (exp sqrt)
noncomputable section

variable {C V : Type*} [DecidableEq C] [Fintype C] [DecidableEq V] [Fintype V]

/-- H is the far-pair count limit, m is the moderate limit on each side.
The order in a pair is right, left. -/
def discarded (C V : Type*) [DecidableEq C] [Fintype C] [DecidableEq V] [Fintype V]
    (H m : ℝ) : Finset (Sample C V) :=
  univ.filter fun x =>
    x.1.2.card + (x.1.1.card : ℝ) ≤ H ∧ (x.1 ∉ moderate C V m ∨ badThree x)

/-- Upper costs for the large right tail, the remaining nonmoderate pairs,
and the moderate pairs having a vertex with three agreeing neighbors. -/
def discardBound (p q : C × V → ℝ) (β y H m δ : ℝ) :=
  let z := (y-1)/Fintype.card V
  let A := ∑ i, p i
  let B := ∑ i, q i
  exp (-(1/z) + (exp (β + z*H/4 + 1) - 1) * (A + B)) +
    sqrt ((exp ((exp 1-1)*B-m) + exp ((exp 1-1)*A-m)) * bound β z (rate univ p) (rate univ q)) +
    sqrt (threeBound C V δ * moderateBound β y (Fintype.card V) m)

variable [Nonempty V] {p q : C × V → ℝ} {β y δ : ℝ}

/-- Both cutoffs must be kept. This bound uses no estimate for the second
moment on the untruncated region. -/
theorem discarded_weight (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hd : 0 ≤ δ) (hP : ∀ i, p i ≤ δ) (hQ : ∀ i, q i ≤ δ)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hy : 1 < y)
    (hs : slope β ((y-1)/Fintype.card V) (rate univ p) ≤ 3) (H m : ℝ) :
    (∑ x ∈ discarded C V H m, joint p q x * rough β y x) ≤ discardBound p q β y H m δ := by
  let z := (y-1)/Fintype.card V
  have hz : 0 < z := div_pos (sub_pos.mpr hy) (by positivity)
  let high := univ.filter fun e : Pair C V =>
    1/z ≤ e.2.card + (e.1.card : ℝ) ∧ e.2.card + (e.1.card : ℝ) ≤ H
  let low := univ.filter fun e : Pair C V => z*e.1.card ≤ 1 ∧ e ∉ moderate C V m
  let rest := (discarded C V H m).filter fun x => x.1 ∉ moderate C V m
  let three := (discarded C V H m).filter fun x => x.1 ∈ moderate C V m
  let G := (univ : Finset (Graph C V))
  let w := fun x => joint p q x * rough β y x
  have hw (x) : 0 ≤ w x :=
    mul_nonneg (mul_nonneg (law_nonneg hp hq _) (prob_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hy.le) _))
  have first := large_tail hp hq β hy.le high
    (m := 1/z) (H := H) (fun e he => (mem_filter.mp he).2)
  have second := label_exception hp hq hb hb' hy.le hs low
    (fun e he => (mem_filter.mp he).2.1)
  have bad := nonmoderate_prob hp hq (E := low) m (fun e he => (mem_filter.mp he).2.2)
  have middle := Real.le_sqrt_of_sq_le (second.trans
    (mul_le_mul_of_nonneg_right bad (show 0 ≤ bound β z (rate univ p) (rate univ q) from
      (Real.exp_pos _).le)))
  have third := graph_exception hp hq hb hy.le three (m := m)
    (fun x hx => (mem_filter.mp (mem_filter.mp hx).2).2)
  have rare := three_prob hp hq hd hP hQ (E := three) (by
    intro x hx
    obtain ⟨he, hm⟩ := mem_filter.mp hx
    exact (mem_filter.mp he).2.2.resolve_left (not_not.mpr hm))
  have small := Real.le_sqrt_of_sq_le (third.trans
    (mul_le_mul_of_nonneg_right rare
      (show 0 ≤ moderateBound β y (Fintype.card V) m from (Real.exp_pos _).le)))
  refine le_trans (cover_two hw (X := rest) (Y := three) ?_) (add_le_add ?_ small)
  · intro x hx
    by_cases h : x.1 ∈ moderate C V m
    · exact Or.inr (mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
  refine le_trans (cover_two hw (X := high ×ˢ G) (Y := low ×ˢ G) ?_) (add_le_add first middle)
  intro x hx
  obtain ⟨he, hn⟩ := mem_filter.mp hx
  rcases le_or_gt (z*x.1.1.card) 1 with cut | cut
  · exact Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, cut, hn⟩, mem_univ _⟩)
  · have low' : 1/z ≤ (x.1.1.card : ℝ) := (div_le_iff₀' hz).mpr cut.le
    exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      low'.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)), (mem_filter.mp he).2.1⟩,
      mem_univ _⟩)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The same estimate for the full product law of two assignments and the
matching graph, before compressing their labels into agreement sets. -/
theorem discarded_full (P Q : LabelLaw (C × V) A)
    (hd : 0 ≤ δ) (hP : ∀ i, P.collision i ≤ δ) (hQ : ∀ i, Q.collision i ≤ δ)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hy : 1 < y)
    (hs : slope β ((y-1)/Fintype.card V) (rate univ P.collision) ≤ 3) (H m : ℝ) :
    (∑ x : Outcome C V A with project x ∈ discarded C V H m,
       fullWeight P Q x * rough β y (project x)) ≤
      discardBound P.collision Q.collision β y H m δ := by
  rw [project_sum P Q _ (rough β y)]
  exact discarded_weight P.collision_bounds Q.collision_bounds hd hP hQ hb hb' hy hs H m

end
end Patterns.Far
