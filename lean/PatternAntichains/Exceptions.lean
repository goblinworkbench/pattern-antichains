import PatternAntichains.FarTail
import PatternAntichains.Sites

/-! Explicit probabilities for the two exceptional events below the cut. -/
namespace Patterns.Far
open Finset Matching Agreement
open scoped Classical
open Real (exp)
noncomputable section

variable {I J : Type*}

/-- Union bound for a cover. The covering events may overlap. -/
theorem cover_sum [DecidableEq I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {E : Finset I} (s : Finset J) (B : J → Finset I)
    (h : ∀ i ∈ E, ∃ j ∈ s, i ∈ B j) :
    (∑ i ∈ E, w i) ≤ ∑ j ∈ s, ∑ i ∈ B j, w i := by
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ s, if i ∈ B j then w i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j, hj, hij⟩ := h i hi
      apply le_trans _ (single_le_sum (f := fun k => if i ∈ B k then w i else 0)
        (fun _ _ => ite_nonneg (hw i) le_rfl) hj)
      simp [hij]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2) (fun i _ _ => hw i)

theorem cover_two [DecidableEq I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {E X Y : Finset I} (h : ∀ i ∈ E, i ∈ X ∨ i ∈ Y) :
    (∑ i ∈ E, w i) ≤ (∑ i ∈ X, w i) + ∑ i ∈ Y, w i := by
  have h' := cover_sum hw (E := E) univ (fun b : Bool => if b then X else Y) (by
    intro i hi
    rcases h i hi with hx | hy
    · exact ⟨true, mem_univ _, hx⟩
    · exact ⟨false, mem_univ _, hy⟩)
  simpa [Fintype.sum_bool, add_comm] using h'

variable [Fintype I] [DecidableEq I] {p : I → ℝ} {δ : ℝ}

/-- A Chernoff bound with unit tilt suffices at twice the asymptotic mean. -/
theorem count_tail (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (m : ℝ) :
    (∑ t : Finset I with m < (t.card : ℝ), mass univ p t) ≤
      exp ((exp 1 - 1)*(∑ i, p i) - m) := by
  have h := mgf_any (p := p) (s := univ) (fun i _ => hp i) 1
  rw [powerset_univ] at h
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), sum_mul]
  have pos (t : Finset I) : 0 ≤ mass univ p t :=
    mass_nonneg (fun i _ => hp i) (mem_powerset.mpr (subset_univ _))
  apply le_trans _ h
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun t _ _ => mul_nonneg (pos t) (Real.exp_pos _).le)
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by rw [mul_one]; exact (mem_filter.mp ht).2.le)) (pos t)

/-- An agreement set meets the neighborhood N in at least three vertices. -/
def triple (N : Finset I) := univ.filter fun t : Finset I => 3 ≤ (N ∩ t).card

theorem triple_prob (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hd' : ∀ i, p i ≤ δ)
    (N : Finset I) :
    (∑ t ∈ triple N, mass univ p t) ≤ (N.card.choose 3 : ℝ) * δ^3 := by
  have hn (t : Finset I) : 0 ≤ mass univ p t :=
    mass_nonneg (fun i _ => hp i) (mem_powerset.mpr (subset_univ _))
  apply le_trans (cover_sum hn (N.powersetCard 3)
    (fun a => univ.powerset.filter fun b => a ⊆ b) ?_)
  · apply le_trans (sum_le_card_nsmul _ _ (δ^3) ?_)
    · rw [card_powersetCard, nsmul_eq_mul]
    intro a ha
    rw [Sites.force _ (subset_univ _), ← (mem_powersetCard.mp ha).2, ← prod_const]
    exact prod_le_prod (fun i _ => (hp i).1) (fun i _ => hd' i)
  · intro t ht
    obtain ⟨a, ha, hcard⟩ := exists_subset_card_eq (mem_filter.mp ht).2
    exact ⟨a, mem_powersetCard.mpr ⟨ha.trans inter_subset_left, hcard⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ha.trans inter_subset_right⟩⟩

def many (N : I → Finset I) := univ.filter fun t : Finset I => ∃ i, t ∈ triple (N i)

theorem many_prob (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hd : 0 ≤ δ) (hd' : ∀ i, p i ≤ δ)
    (N : I → Finset I) {d : ℕ} (degree : ∀ i, (N i).card ≤ d) :
    (∑ t ∈ many N, mass univ p t) ≤ (Fintype.card I : ℝ) * (d.choose 3 * δ^3) := by
  have hn (t : Finset I) : 0 ≤ mass univ p t :=
    mass_nonneg (fun i _ => hp i) (mem_powerset.mpr (subset_univ _))
  apply le_trans (cover_sum hn univ (fun i => triple (N i)) ?_)
  · apply le_trans (sum_le_card_nsmul _ _ ((d.choose 3 : ℝ) * δ^3) ?_)
    · rw [card_univ, nsmul_eq_mul]
    intro i _
    apply (triple_prob hp hd' _).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 3 (degree i))
      (by positivity)
  · intro t ht
    obtain ⟨i, hi⟩ := (mem_filter.mp ht).2
    exact ⟨i, mem_univ _, hi⟩

section Model
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {P Q : C × V → ℝ}

theorem pair_cover (hp : ∀ i, 0 ≤ P i ∧ P i ≤ 1) (hq : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    {E : Finset (Pair C V)} (R L : Finset (Finset (C × V)))
    (cover : ∀ e ∈ E, e.1 ∈ R ∨ e.2 ∈ L) :
    (∑ e ∈ E, law univ univ P Q e) ≤ (∑ t ∈ R, mass univ Q t) + ∑ t ∈ L, mass univ P t := by
  apply le_trans (cover_two (law_nonneg hp hq) (X := R ×ˢ univ) (Y := univ ×ˢ L) ?_)
  · have hs (w : C × V → ℝ) : ∑ a, mass univ w a = 1 := by
      simpa only [powerset_univ] using mass_sum univ w
    rw [sum_product, sum_product]
    simp only [law, ← mul_sum, hs, mul_one, ← sum_mul, one_mul, le_refl]
  · intro e he
    simpa using cover e he

theorem nonmoderate_prob (hp : ∀ i, 0 ≤ P i ∧ P i ≤ 1) (hq : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    {E : Finset (Pair C V)} (m : ℝ) (bad : ∀ e ∈ E, e ∉ moderate C V m) :
    (∑ e ∈ E, law univ univ P Q e) ≤
      exp ((exp 1-1)*(∑ i, Q i)-m) + exp ((exp 1-1)*(∑ i, P i)-m) := by
  apply le_trans _ (add_le_add (count_tail hq m) (count_tail hp m))
  apply pair_cover hp hq
  intro e he
  by_contra! h
  simp only [mem_filter, mem_univ, true_and, not_lt] at h
  exact bad e he (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Neighbors on the right of a left vertex, one per right class. -/
def rightN (g : Graph C V) (x : C × V) :=
  univ.image fun j : C => (j, g (x.1,j) x.2)

/-- Neighbors on the left of a right vertex, using the inverse matchings. -/
def leftN (g : Graph C V) (x : C × V) :=
  univ.image fun i : C => (i, (g (i,x.1)).symm x.2)

def badThree (x : Sample C V) : Prop :=
  x.1.1 ∈ many (rightN x.2) ∨ x.1.2 ∈ many (leftN x.2)

def threeBound (C V : Type*) [Fintype C] [Fintype V] (δ : ℝ) :=
  2 * Fintype.card (C × V) * ((Fintype.card C).choose 3 * δ^3)

/-- Step 5, before weighting by the edge count. Uniform over graphs. -/
theorem fixed_three (hp : ∀ i, 0 ≤ P i ∧ P i ≤ 1) (hq : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (hd : 0 ≤ δ) (hP : ∀ i, P i ≤ δ) (hQ : ∀ i, Q i ≤ δ) (g : Graph C V) :
    (∑ e : Pair C V with badThree (e,g), law univ univ P Q e) ≤ threeBound C V δ := by
  refine le_trans (pair_cover (E := univ.filter fun e => badThree (e,g)) hp hq (many (rightN g)) (many (leftN g))
    (fun _ he => (mem_filter.mp he).2)) ?_
  have right (i) : (rightN g i).card ≤ Fintype.card C :=
    card_image_le.trans_eq card_univ
  have left (i) : (leftN g i).card ≤ Fintype.card C :=
    card_image_le.trans_eq card_univ
  apply le_trans (add_le_add (many_prob hq hd hQ _ right) (many_prob hp hd hP _ left))
  exact le_of_eq (by unfold threeBound; ring)

/-- The bound survives the graph average, even for a subset of the event. -/
theorem three_prob (hp : ∀ i, 0 ≤ P i ∧ P i ≤ 1) (hq : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (hd : 0 ≤ δ) (hP : ∀ i, P i ≤ δ) (hQ : ∀ i, Q i ≤ δ)
    {E : Finset (Sample C V)} (bad : ∀ x ∈ E, badThree x) :
    (∑ x ∈ E, joint P Q x) ≤ threeBound C V δ := by
  let T := univ.filter (badThree (C := C) (V := V))
  have sub : E ⊆ T := fun x hx => mem_filter.mpr ⟨mem_univ _, bad x hx⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => mul_nonneg (law_nonneg hp hq _) (prob_nonneg _)))
  unfold T
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ g : Graph C V, threeBound C V δ * prob g := by
      apply sum_le_sum
      intro g _
      rw [← sum_filter]
      simp only [← sum_mul]
      exact mul_le_mul_of_nonneg_right (fixed_three hp hq hd hP hQ g) (prob_nonneg g)
    _ = _ := by rw [← mul_sum, prob_sum, mul_one]

end Model
end
end Patterns.Far
