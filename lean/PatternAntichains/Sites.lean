import PatternAntichains.Agreement

/-! Independent site tables for §6. A site is indexed by its edge and both
labels. Results include the diagonal pair and empty edge sets. -/
namespace Patterns.Sites
open Finset Agreement
noncomputable section

variable {I : Type*} [DecidableEq I] {s a b c : Finset I}

/-- Forcing a set of sites open, summing out every other site. -/
theorem force (p : I → ℝ) (ha : a ⊆ s) :
    (∑ t ∈ s.powerset with a ⊆ t, mass s p t) = ∏ i ∈ a, p i := by
  let g := fun i => if i ∈ a then 0 else 1 - p i
  have hterm (t : Finset I) :
      (if a ⊆ t then mass s p t else 0) = (∏ i ∈ t, p i) * ∏ i ∈ s \ t, g i := by
    by_cases h : a ⊆ t
    · rw [if_pos h, mass]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      exact (if_neg (fun hai => (mem_sdiff.mp hi).2 (h hai))).symm
    · obtain ⟨i, hi, ht⟩ := not_subset.mp h
      rw [if_neg h, prod_eq_zero (mem_sdiff.mpr ⟨ha hi, ht⟩) (show g i = 0 from if_pos hi),
        mul_zero]
  rw [sum_filter]
  simp_rw [hterm]
  rw [← prod_add, ← inter_eq_right.mpr ha, ← filter_mem_eq_inter, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ a <;> simp [g, h]

theorem force_const (p : ℝ) (ha : a ⊆ s) :
    (∑ t ∈ s.powerset with a ⊆ t, mass s (fun _ => p) t) = p ^ a.card := by
  rw [force _ ha, prod_const]

/-- Step 6. Exact probability of avoiding two fully open lines, conditional
on the solution sites c being open. The lines may overlap each other. -/
theorem avoid_lines {p : ℝ} (hp : 0 < p) (ha : a ⊆ s) (hb : b ⊆ s) (hc : c ⊆ s)
    (hca : Disjoint c a) (hcb : Disjoint c b) :
    (∑ t ∈ s.powerset with c ⊆ t ∧ ¬a ⊆ t ∧ ¬b ⊆ t, mass s (fun _ => p) t) / p ^ c.card =
      1 - p ^ a.card - p ^ b.card + p ^ (a ∪ b).card := by
  let w := mass s (fun _ => p)
  have h (t : Finset I) :
      (if c ⊆ t ∧ ¬a ⊆ t ∧ ¬b ⊆ t then w t else 0) =
        (if c ⊆ t then w t else 0) - (if c ∪ a ⊆ t then w t else 0) -
        (if c ∪ b ⊆ t then w t else 0) + (if c ∪ (a ∪ b) ⊆ t then w t else 0) := by
    by_cases x : c ⊆ t <;> by_cases y : a ⊆ t <;> by_cases z : b ⊆ t <;>
      simp [union_subset_iff, x, y, z]
  rw [sum_filter]
  change (∑ t ∈ s.powerset, if c ⊆ t ∧ ¬a ⊆ t ∧ ¬b ⊆ t then w t else 0) / _ = _
  simp_rw [h]
  unfold w
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, ← sum_filter, force_const p hc, force_const p (union_subset hc ha),
    force_const p (union_subset hc hb), force_const p (union_subset hc (union_subset ha hb)),
    card_union_of_disjoint hca, card_union_of_disjoint hcb,
    card_union_of_disjoint (disjoint_union_right.mpr ⟨hca, hcb⟩), pow_add, pow_add, pow_add,
    div_eq_iff (pow_ne_zero _ hp.ne')]
  ring

variable {L R A : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq A]

abbrev Site (L R A : Type*) := (L × R) × (A × A)

def used (E : Finset (L × R)) (x : L → A) (y : R → A) : Finset (Site L R A) :=
  E.image fun e => (e, x e.1, y e.2)

def internal (E : Finset (L × R)) (x : L → A) (y : R → A) (u : L → A) (v : R → A) :=
  E.filter fun e => x e.1 = u e.1 ∧ y e.2 = v e.2

variable (E : Finset (L × R)) (x : L → A) (y : R → A) (u : L → A) (v : R → A)

theorem used_card : (used E x y).card = E.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem shared : used E x y ∩ used E u v = used (internal E x y u v) x y := by
  ext z
  constructor
  · intro h
    obtain ⟨h, k⟩ := mem_inter.mp h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨f, _, heq⟩ := mem_image.mp k
    have hf : f = e := congrArg Prod.fst heq
    subst f
    have hxy := Prod.mk.inj (Prod.mk.inj heq).2
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hxy.1.symm, hxy.2.symm⟩, rfl⟩
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨he, hx, hy⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨mem_image_of_mem _ he, mem_image.mpr ⟨e, he, by simp [hx, hy]⟩⟩

/-- Step 0, the joint solution probability before canonicality. -/
theorem both_solve (p : ℝ) {s : Finset (Site L R A)} (hx : used E x y ⊆ s)
    (hu : used E u v ⊆ s) :
    (∑ t ∈ s.powerset with used E x y ⊆ t ∧ used E u v ⊆ t, mass s (fun _ => p) t) =
      p ^ (2 * E.card - (internal E x y u v).card) := by
  have hc := card_union_add_card_inter (used E x y) (used E u v)
  rw [shared, used_card, used_card, used_card] at hc
  simp_rw [← union_subset_iff]
  rw [force_const _ (union_subset hx hu)]
  congr 1
  omega

end
end Patterns.Sites
