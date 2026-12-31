import PatternAntichains.Sites

/-! §§6.3 and 6.5. Exact avoidance probabilities under conditioning on
solution sites. Lines may intersect within a block but never across blocks. -/
namespace Patterns.Sites
open Finset Agreement
open scoped Classical
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def blocks (s : Finset I) (p : ℝ) (c : Finset I) (a b : J → Finset I) (T : Finset J) :=
  ∑ t ∈ s.powerset with c ⊆ t ∧ ∀ j ∈ T, ¬a j ⊆ t ∧ ¬b j ⊆ t, mass s (fun _ => p) t

/-- Add a block by inclusion-exclusion, leaving all the old tests in place. -/
theorem blocks_insert (s : Finset I) (p : ℝ) (c : Finset I) (a b : J → Finset I)
    (T : Finset J) (i : J) :
    blocks s p c a b (insert i T) =
      blocks s p c a b T - blocks s p (c ∪ a i) a b T - blocks s p (c ∪ b i) a b T +
      blocks s p (c ∪ (a i ∪ b i)) a b T := by
  unfold blocks
  simp only [sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases x : c ⊆ t <;> by_cases y : a i ⊆ t <;> by_cases z : b i ⊆ t <;>
    simp [union_subset_iff, x, y, z]

def factor (p : ℝ) (a b : Finset I) :=
  1 - p ^ a.card - p ^ b.card + p ^ (a ∪ b).card

/-- Exact product, including the probability that the forced sites c are open.
Use a j = b j when there is only one lower line at this alternative. -/
theorem blocks_product {s c : Finset I} (p : ℝ) (a b : J → Finset I) (T : Finset J)
    (hc : c ⊆ s) (sub : ∀ i ∈ T, a i ∪ b i ⊆ s)
    (off : ∀ i ∈ T, Disjoint c (a i ∪ b i))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (a i ∪ b i) (a j ∪ b j)) :
    blocks s p c a b T = p ^ c.card * ∏ i ∈ T, factor p (a i) (b i) := by
  induction T using Finset.induction_on generalizing c with
  | empty => simpa [blocks] using force_const p hc
  | @insert i T hi ih =>
    have sub' (j) (hj : j ∈ T) := sub j (mem_insert_of_mem hj)
    have off' (j) (hj : j ∈ T) := off j (mem_insert_of_mem hj)
    have sep' (j) (hj : j ∈ T) (k) (hk : k ∈ T) :=
      sep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have si := sub i (mem_insert_self _ _)
    have oi := off i (mem_insert_self _ _)
    have extend (u : Finset I) (hu : u ⊆ a i ∪ b i) :
        blocks s p (c ∪ u) a b T = p ^ c.card * p ^ u.card *
          ∏ j ∈ T, factor p (a j) (b j) := by
      have o (j) (hj : j ∈ T) : Disjoint (c ∪ u) (a j ∪ b j) :=
        disjoint_union_left.mpr ⟨off' j hj, (sep i (mem_insert_self _ _)
          j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm).mono_left hu⟩
      rw [ih (union_subset hc (hu.trans si)) sub' o sep',
        card_union_of_disjoint (oi.mono_right hu), pow_add]
    rw [blocks_insert, ih hc sub' off' sep', extend (a i) subset_union_left,
      extend (b i) subset_union_right, extend _ Subset.rfl, prod_insert hi, factor]
    ring

/-- Step 1. Conditional probability for disjoint retained single changes. -/
theorem disjoint_lines {s c : Finset I} {p : ℝ} (hp : 0 < p) (a : J → Finset I)
    (T : Finset J) {d : ℕ} (size : ∀ i ∈ T, (a i).card = d)
    (hc : c ⊆ s) (sub : ∀ i ∈ T, a i ⊆ s) (off : ∀ i ∈ T, Disjoint c (a i))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (a i) (a j)) :
    (∑ t ∈ s.powerset with c ⊆ t ∧ ∀ i ∈ T, ¬a i ⊆ t, mass s (fun _ => p) t) / p ^ c.card =
      (1 - p ^ d) ^ T.card := by
  have h := blocks_product p a a T hc (by simpa) (by simpa) (by simpa)
  have f (i) (hi : i ∈ T) : factor p (a i) (a i) = 1 - p^d := by
    rw [factor, union_idempotent, size i hi]
    ring
  rw [prod_congr rfl f, prod_const] at h
  rw [div_eq_iff (pow_ne_zero _ hp.ne'), mul_comm]
  simpa [blocks] using h

/-- A block with just one retained lower line is encoded by repeating it.
The distinct two-line blocks in the application have at most two common sites. -/
def baseline (q : ℝ) (a b : Finset I) := if a = b then 1-q else (1-q)^2

def correction (p q : ℝ) := q^2 * (p⁻¹^2 - 1) / (1-q)^2

theorem factor_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) {d : ℕ} (hd : 0 < d)
    {a b : Finset I} (ha : a.card = d) (hb : b.card = d)
    (overlap : a ≠ b → (a ∩ b).card ≤ 2) :
    baseline (p^d) a b ≤ factor p a b ∧
      factor p a b ≤ baseline (p^d) a b * Real.exp (correction p (p^d)) := by
  have hq := sub_pos.mpr (pow_lt_one₀ hp.le hp' hd.ne')
  have hi := (one_le_inv₀ hp).mpr hp'.le
  have hx : 0 ≤ correction p (p^d) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ hi))) (sq_nonneg _)
  by_cases he : a = b
  · subst b
    have h : factor p a a = 1-p^d := by rw [factor, union_idempotent, ha]; ring
    rw [h, baseline, if_pos rfl]
    exact ⟨le_rfl, le_mul_of_one_le_right hq.le (Real.one_le_exp_iff.mpr hx)⟩
  have union : (a ∪ b).card = d+d-(a ∩ b).card := by
    have := card_union_add_card_inter a b
    omega
  have form : factor p a b =
      (1-p^d)^2 + (p^d)^2 * (p⁻¹^(a ∩ b).card - 1) := by
    rw [factor, ha, hb, union, pow_sub₀ p hp.ne' (by
      have h := card_le_card (inter_subset_left : a ∩ b ⊆ a)
      omega), pow_add, inv_pow]
    ring
  rw [baseline, if_neg he, form]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_pow₀ hi)))
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _))
    rw [mul_add, correction, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne'), mul_one, add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub (pow_le_pow_right₀ hi (overlap he)) le_rfl) (sq_nonneg _)) _

/-- Step 6. The accumulated relative error is at most exp(number of
blocks times correction), even when the baseline is very small. -/
theorem retained_lines {s c : Finset I} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {d : ℕ} (hd : 0 < d) (a b : J → Finset I) (T : Finset J)
    (hc : c ⊆ s) (sub : ∀ i ∈ T, a i ∪ b i ⊆ s)
    (off : ∀ i ∈ T, Disjoint c (a i ∪ b i))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (a i ∪ b i) (a j ∪ b j))
    (size : ∀ i ∈ T, (a i).card = d ∧ (b i).card = d)
    (overlap : ∀ i ∈ T, a i ≠ b i → (a i ∩ b i).card ≤ 2) :
    let base := ∏ i ∈ T, baseline (p^d) (a i) (b i)
    base ≤ blocks s p c a b T / p^c.card ∧
      blocks s p c a b T / p^c.card ≤ base * Real.exp (T.card * correction p (p^d)) := by
  dsimp only
  rw [blocks_product p a b T hc sub off sep, mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  have h (i) (hi : i ∈ T) :=
    factor_bounds hp hp' hd (size i hi).1 (size i hi).2 (overlap i hi)
  have pos (i) : 0 ≤ baseline (p^d) (a i) (b i) := by
    unfold baseline
    split
    · exact sub_nonneg.mpr (pow_le_one₀ hp.le hp'.le)
    · exact sq_nonneg _
  refine ⟨prod_le_prod (fun i _ => pos i) (fun i hi => (h i hi).1), ?_⟩
  rw [Real.exp_nat_mul, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod (fun i hi => (pos i).trans (h i hi).1) (fun i hi => (h i hi).2)

end
end Patterns.Sites
