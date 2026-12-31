import PatternAntichains.LineBlocks

/-! Forcing residual sites after excluding lower lines, including two
double changes using a common bridge (§6.5, Step 7). -/
namespace Patterns.Sites
open Finset Agreement
open scoped Classical
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- Additional sites R are open. Only the remaining part of each forbidden
line now matters for its avoidance test. -/
theorem trim (s : Finset I) (p : ℝ) (c R : Finset I) (a b : J → Finset I) (T : Finset J) :
    blocks s p (c ∪ R) a b T =
      blocks s p (c ∪ R) (fun i => a i \ R) (fun i => b i \ R) T := by
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  have h (ht : c ∪ R ⊆ t) (u : Finset I) : u \ R ⊆ t ↔ u ⊆ t := by
    constructor
    · intro k j hj
      by_cases h : j ∈ R
      · exact (union_subset_iff.mp ht).2 h
      · exact k (mem_sdiff.mpr ⟨hj, h⟩)
    · exact fun k => sdiff_subset.trans k
  by_cases ht : c ∪ R ⊆ t <;> simp [ht, h]

/-- Exact multiplier when each affected lower line has just its unused site
left. Unaffected blocks may include two partially overlapping lower lines.
The identity is valid without dividing by a conditioning probability. -/
theorem residual_sites {s c R : Finset I} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {d : ℕ} (hd : 0 < d) (a b : J → Finset I) (T L : Finset J)
    (hc : c ⊆ s) (sub : ∀ i ∈ T, a i ∪ b i ⊆ s)
    (off : ∀ i ∈ T, Disjoint c (a i ∪ b i))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (a i ∪ b i) (a j ∪ b j))
    (hr : R ⊆ s) (free : Disjoint c R) (hl : L ⊆ T)
    (affected : ∀ i ∈ L, a i = b i ∧ (a i).card = d ∧ (a i \ R).card = 1)
    (other : ∀ i ∈ T, i ∉ L → Disjoint (a i ∪ b i) R) :
    blocks s p (c ∪ R) a b T =
      blocks s p c a b T * p^R.card * ((1-p)/(1-p^d))^L.card := by
  let A := fun i => a i \ R
  let B := fun i => b i \ R
  let z := (1-p)/(1-p^d)
  have z0 := (sub_pos.mpr (pow_lt_one₀ hp.le hp' hd.ne')).ne'
  have u (i) : A i ∪ B i ⊆ a i ∪ b i := union_subset_union sdiff_subset sdiff_subset
  have newSub (i) (hi : i ∈ T) := (u i).trans (sub i hi)
  have newOff (i) (hi : i ∈ T) : Disjoint (c ∪ R) (A i ∪ B i) :=
    disjoint_union_left.mpr ⟨(off i hi).mono_right (u i),
      disjoint_union_right.mpr ⟨disjoint_sdiff, disjoint_sdiff⟩⟩
  have newSep (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) :=
    (sep i hi j hj hne).mono (u i) (u j)
  have changeFactor (i) (hi : i ∈ T) :
      factor p (A i) (B i) = factor p (a i) (b i) * (if i ∈ L then z else 1) := by
    by_cases h : i ∈ L
    · obtain ⟨he, hsize, hleft⟩ := affected i h
      have one (f : Finset I) : factor p f f = 1-p^f.card := by
        rw [factor, union_idempotent]
        ring
      unfold A B z
      rw [if_pos h, ← he, one, one, hleft, hsize, pow_one, mul_div_cancel₀ _ z0]
    · obtain ⟨ha,hb⟩ := disjoint_union_left.mp (other i hi h)
      unfold A B
      rw [sdiff_eq_self_of_disjoint ha, sdiff_eq_self_of_disjoint hb, if_neg h, mul_one]
  rw [trim, blocks_product p A B T (union_subset hc hr) newSub newOff newSep,
    blocks_product p a b T hc sub off sep, card_union_of_disjoint free, pow_add,
    prod_congr rfl changeFactor, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter,
    inter_eq_right.mpr hl, prod_const]
  unfold z
  ring

/-- Four disjoint residual lines and one fresh bridge. Even when the
bridge is shared it contributes only one factor of p. -/
theorem shared_bridge {s c : Finset I} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {d : ℕ} (hd : 0 < d) (a b : J → Finset I) (T L : Finset J)
    (hc : c ⊆ s) (sub : ∀ i ∈ T, a i ∪ b i ⊆ s)
    (off : ∀ i ∈ T, Disjoint c (a i ∪ b i))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (a i ∪ b i) (a j ∪ b j))
    (parts : Fin 4 → Finset I) (bridge : I)
    (size : ∀ i, (parts i).card = d-1)
    (pairwise : (Set.univ : Set (Fin 4)).PairwiseDisjoint parts)
    (fresh : bridge ∉ univ.biUnion parts)
    (R : Finset I) (shape : R = insert bridge (univ.biUnion parts))
    (hr : R ⊆ s) (free : Disjoint c R) (hl : L ⊆ T)
    (affected : ∀ i ∈ L, a i = b i ∧ (a i).card = d ∧ (a i \ R).card = 1)
    (other : ∀ i ∈ T, i ∉ L → Disjoint (a i ∪ b i) R) :
    blocks s p (c ∪ R) a b T =
      blocks s p c a b T * p^(4*(d-1)+1) * ((1-p)/(1-p^d))^L.card := by
  have n : R.card = 4*(d-1)+1 := by
    rw [shape, card_insert_of_notMem fresh, card_biUnion (by simpa using pairwise)]
    simp [size]
  rw [residual_sites hp hp' hd a b T L hc sub off sep hr free hl affected other, n]

end
end Patterns.Sites
