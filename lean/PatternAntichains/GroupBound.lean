import PatternAntichains.WindowLaw
import PatternAntichains.Realize

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Reserve

def Blueprint.chosen {π} (p : Padding B.D (top B.M) π)
    (F : Finset (Word l)) (k : Word l → ℕ) :=
  F.biUnion fun a => (slice (B.keys p) a (k a)).filter fun U => B.bottom ≤ pattern π U

variable {π : Pattern} (p : Padding B.D (top B.M) π)
variable (F : Finset (Word l)) (k : Word l → ℕ) (t : Word l → ℝ)

theorem Blueprint.chosen_mem (U) : U ∈ B.chosen p F k ↔
    B.wordOf p U ∈ F ∧ U.card = k (B.wordOf p U) ∧ B.bottom ≤ pattern π U := by
  simp only [chosen,mem_biUnion,mem_filter,mem_slice]
  constructor
  · rintro ⟨a,h,⟨rfl,w⟩,v⟩
    exact ⟨h,w,v⟩
  rintro ⟨h,w,v⟩
  exact ⟨_,h,⟨rfl,w⟩,v⟩

theorem Blueprint.chosen_card :
    (B.chosen p F k).card = ∑ a ∈ F,
      ((slice (B.keys p) a (k a)).filter fun U => B.bottom ≤ pattern π U).card := by
  apply card_biUnion
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro U u v
  have e := ((mem_slice _ _ _ _).mp (mem_filter.mp u).1).1
  have f := ((mem_slice _ _ _ _).mp (mem_filter.mp v).1).1
  exact ne (e.symm.trans f)

theorem Blueprint.group_bound (ht : Antitone t) {r}
    (sep : ∀ a ∈ F, ∀ b ∈ F, k a < k b → t a < t b)
    (few : (F.image k).card ≤ r) :
    (B.chosen p F k).card ≤ widthAtMost B.bottom π r + (misses (Clean p (B.L/2))).card := by
  let C := B.chosen p F k
  let E := misses (Clean p (B.L/2))
  let S := C \ E
  have m (U) (h : U ∈ S) := (B.chosen_mem p F k U).mp (mem_sdiff.mp h).1
  have clean (U) (h : U ∈ S) : Clean p (B.L/2) U := by
    by_contra bad
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have small : (S.image card).card ≤ r := by
    apply le_trans _ few
    refine card_le_card (image_subset_iff.mpr ?_)
    intro U h
    exact mem_image.mpr ⟨_,(m U h).1,(m U h).2.1.symm⟩
  have group (U) (h : U ∈ S) (V) (g : V ∈ S) (l : U.card < V.card) :
      t (B.wordOf p U) < t (B.wordOf p V) := by
    apply sep _ (m U h).1 _ (m V g).1
    rwa [← (m U h).2.1,← (m V g).2.1]
  have w := (B.select p S t ht
    (fun U h => ⟨clean U h,(B.occurs p (clean U h)).mp (m U h).2.2⟩) group small).2
  have c : C ⊆ S ∪ E := by
    intro U h
    by_cases e : U ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,e⟩)
  exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_right w _))

/-- Binomial lower bound for separated groups. The entire loss for failed
strip tests is charged once across the union, including reserve squares. -/
theorem Blueprint.payoff (ht : Antitone t) {r} {δ : ℝ}
    (sep : ∀ a ∈ F, ∀ b ∈ F, k a < k b → t a < t b)
    (few : (F.image k).card ≤ r) (feasible : ∀ a ∈ F, a.card ≤ k a)
    (high : ∀ a ∈ F, (badAt (B.keys p) a (fun U => B.bottom ≤ pattern π U) (k a) : ℝ) ≤
      δ*(slice (B.keys p) a (k a)).card) :
    (1-δ) * ∑ a ∈ F, ((π.len-l).choose (k a-a.card) : ℝ) ≤
      (widthAtMost B.bottom π r : ℝ) + 2*π.len*2^(π.len:ℕ)/2^min (B.L/2) (B.D/20) := by
  have h := B.group_bound p F k t ht sep few
  rw [B.chosen_card] at h
  have c := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_sum,Nat.cast_add] at c
  refine le_trans ?_ (c.trans (add_le_add le_rfl ?_))
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    have j : Function.Injective (B.keys p) := p.matches.1.injective.comp B.distinct
    have u := slice_size _ a j (feasible a ha)
    rw [Fintype.card_fin] at u
    rw [← u]
    have v := congrArg (fun z : ℕ => (z:ℝ))
      (partition_slice (B.keys p) a (fun U => B.bottom ≤ pattern π U) (k a))
    simp only [Nat.cast_add] at v
    linarith only [v,high a ha]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast bad_choices p B.big (show 0 < B.L/2 by have := B.wide; omega)

end
end Patterns.Array
