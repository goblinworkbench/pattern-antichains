import PatternAntichains.Marked
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Chain capacities for the actual two readings of marked cells. The
same reversed-rectangle calculation handles ties and both ends of the fill. -/
namespace Patterns.Array
open Finset Marked
open scoped Classical
noncomputable section

variable {M : Finset Cell} {C : Positions (top M)}

theorem row_inj (hc : IncreasingOn (top M) C) : Set.InjOn (row M) ↑C := by
  intro i hi j hj h
  rcases lt_trichotomy i j with l|e|l
  · exact ((hc _ hi _ hj l).not_gt (same_row M i j l h)).elim
  · exact e
  · exact ((hc _ hj _ hi l).not_gt (same_row M j i l h.symm)).elim

theorem by_rows (hc : IncreasingOn (top M) C) (S : Positions (top M)) (R : Finset ℕ)
    (h : ∀ i ∈ C ∩ S, row M i ∈ R) : (C ∩ S).card ≤ R.card := by
  have inj : Set.InjOn (row M) ↑(C ∩ S) := (row_inj hc).mono (show C ∩ S ⊆ C from inter_subset_left)
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr h)

structure Rect where
  r : ℕ
  c : ℕ
  height : ℕ
  width : ℕ

def Rect.inside (b : Rect) (z : Cell) :=
  b.r ≤ z.1 ∧ z.1 < b.r+b.height ∧ b.c ≤ z.2 ∧ z.2 < b.c+b.width

def Rect.before (b t : Rect) :=
  b.r + b.height ≤ t.r ∧ t.c + t.width ≤ b.c

theorem Rect.exclude {a b : Rect} (h : a.before b) (hc : IncreasingOn (top M) C)
    {i j} (hi : i ∈ C) (hj : j ∈ C) (e : a.inside (cell M i)) (f : b.inside (cell M j)) :
    False := by
  have r : row M i < row M j := lt_of_lt_of_le e.2.1 (h.1.trans f.1)
  have c : col M j < col M i := lt_of_lt_of_le f.2.2.2 (h.2.trans e.2.2.1)
  exact c.not_ge (cols M (hc _ hi _ hj ((pos_lt M _ _).mpr (.inl r))))

/-- Rectangles occur in one order by rows and the reverse order by columns.
The rectangles may be only partially marked. -/
structure ReverseCover (M : Finset Cell) (S : Positions (top M)) (n : ℕ) where
  boxes : Finset Rect
  cover : ∀ i ∈ S, ∃ b ∈ boxes, b.inside (cell M i)
  small : ∀ b ∈ boxes, b.height ≤ n
  order : ∀ b ∈ boxes, ∀ t ∈ boxes, b ≠ t → b.before t ∨ t.before b

theorem ReverseCover.capacity {S : Positions (top M)} {n : ℕ} (B : ReverseCover M S n)
    (hc : IncreasingOn (top M) C) : (C ∩ S).card ≤ n := by
  rcases (C ∩ S).eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  obtain ⟨a,ha,e⟩ := B.cover i (mem_inter.mp hi).2
  have only : ∀ j ∈ C ∩ S, row M j ∈ Ico a.r (a.r+a.height) := by
    intro j hj
    obtain ⟨b,hb,f⟩ := B.cover j (mem_inter.mp hj).2
    have h : a = b := by
      by_contra ne
      rcases B.order a ha b hb ne with ab|ba
      · exact Rect.exclude ab hc (mem_inter.mp hi).1 (mem_inter.mp hj).1 e f
      · exact Rect.exclude ba hc (mem_inter.mp hj).1 (mem_inter.mp hi).1 f e
    subst b
    exact mem_Ico.mpr ⟨f.1,f.2.1⟩
  refine (by_rows hc S _ only).trans ?_
  simpa using B.small a ha

/-- In end-anchor rows the fill has 2L available rows in total. In band
rows, the two reversed partitions can each use one group of at most 2L. -/
theorem fill_capacity {A B F : Positions (top M)} {L : ℕ}
    (ends : (F.image (row M)).card ≤ 2*L)
    (lo : ReverseCover M A (2*L)) (hi : ReverseCover M B (2*L))
    (hc : IncreasingOn (top M) C) : (C ∩ (F ∪ A ∪ B)).card ≤ 6*L := by
  have h := (by_rows hc F _ fun i m => mem_image_of_mem (row M) (mem_inter.mp m).2).trans ends
  rw [inter_union_distrib_left,inter_union_distrib_left]
  have u := card_union_le (C ∩ F) (C ∩ A)
  have v := card_union_le ((C ∩ F) ∪ (C ∩ A)) (C ∩ B)
  have a := lo.capacity hc
  have b := hi.capacity hc
  omega

end
end Patterns.Array
