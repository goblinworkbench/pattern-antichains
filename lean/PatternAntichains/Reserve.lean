import PatternAntichains.Terminal
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Concrete D × D reserve pieces in §9. Extra interior cells are arbitrary.
Hitting the four boundary strips suffices for decoding and skew rigidity. -/
namespace Patterns.Reserve
open Finset Marked Skew
noncomputable section

def rim (D : ℕ) := range (D/20) ∪ Ico (D-D/20) D
def border (D : ℕ) : Finset Cell := (range D ×ˢ rim D) ∪ (rim D ×ˢ range D)
def square (D : ℕ) : Finset Cell := range D ×ˢ range D

theorem border_subset (D : ℕ) : border D ⊆ square D := by
  have h : rim D ⊆ range D := by
    intro i hi
    simp only [rim,mem_union,mem_Ico,mem_range] at hi ⊢
    omega
  exact union_subset (product_subset_product (Subset.refl _) h)
    (product_subset_product h (Subset.refl _))

theorem border_size (D : ℕ) : 5*(border D).card ≤ D^2 := by
  have r : (rim D).card ≤ 2*(D/20) := by
    refine (card_union_le _ _).trans ?_
    rw [card_range,Nat.card_Ico]
    omega
  have h := card_union_le (range D ×ˢ rim D) (rim D ×ˢ range D)
  rw [card_product,card_product,card_range,mul_comm (rim D).card] at h
  have k := Nat.mul_le_mul_left D (show 10*(rim D).card ≤ D by omega)
  rw [← mul_assoc,mul_comm D 10,mul_assoc] at k
  rw [border,sq]
  omega

theorem piece {D n : ℕ} (lo : D^2 ≤ 2*n) (hi : n ≤ D^2) :
    ∃ M : Finset Cell, border D ⊆ M ∧ M ⊆ square D ∧ (top M).len = n := by
  exact exists_subsuperset_card_eq (border_subset D) (by have := border_size D; omega)
    (by simpa [square,sq] using hi)

variable {D : ℕ} {M : Finset Cell} {S T : Positions (top M)}

structure Good (D : ℕ) (M : Finset Cell) (S : Positions (top M)) : Prop where
  large : 20 ≤ D
  inside : M ⊆ square D
  rows : ∀ r < D,
    (∃ i ∈ S, row M i = r ∧ col M i < D/20) ∧
    (∃ j ∈ S, row M j = r ∧ D-D/20 ≤ col M j)
  cols : ∀ c < D,
    (∃ i ∈ S, col M i = c ∧ row M i < D/20) ∧
    (∃ j ∈ S, col M j = c ∧ D-D/20 ≤ row M j)

theorem bounds (h : M ⊆ square D) (i : Fin (top M).len) :
    row M i < D ∧ col M i < D := by
  have p := mem_product.mp (h (marked M i))
  exact ⟨mem_range.mp p.1,mem_range.mp p.2⟩

theorem Good.witnesses (h : Good D M S) : Witnesses M S := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i _ k hk
    obtain ⟨j,hj,e,_⟩ := (h.rows k (hk.trans_lt (bounds h.inside i).1)).1
    exact ⟨j,hj,e⟩
  · intro i _ k hk
    obtain ⟨j,hj,e,_⟩ := (h.cols k (hk.trans_lt (bounds h.inside i).2)).1
    exact ⟨j,hj,e⟩
  · intro i _ j _ _
    obtain ⟨a,ha,ea,la⟩ := (h.rows _ (bounds h.inside i).1).1
    obtain ⟨b,hb,eb,lb⟩ := (h.rows _ (bounds h.inside j).1).2
    exact ⟨a,ha,b,hb,ea,eb,by omega⟩
  · intro i _ j _ _
    obtain ⟨a,ha,ea,la⟩ := (h.cols _ (bounds h.inside i).2).2
    obtain ⟨b,hb,eb,lb⟩ := (h.cols _ (bounds h.inside j).2).1
    exact ⟨a,ha,b,hb,ea,eb,by omega⟩

theorem Good.recover (h : Good D M S) (k : Good D M T)
    (eq : pattern (top M) S = pattern (top M) T) : S = T :=
  decode M h.witnesses k.witnesses eq

/-- The first and last columns give a pair of reference marks. Every
selected entry forms an increasing pair with at least one of them. -/
theorem Good.linked (h : Good D M S) : Linked (top M) S := by
  have hd := h.large
  obtain ⟨a,ha,ca,ra⟩ := (h.cols 0 (by omega)).1
  obtain ⟨b,hb,cb,rb⟩ := (h.cols (D-1) (by omega)).2
  refine ⟨⟨a,ha⟩,?_⟩
  intro P hp
  have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S) (r : row M i < row M j)
      (c : col M i ≤ col M j) : P i ↔ P j := by
    obtain ⟨l,v⟩ := (increasing_pair M i j).mpr ⟨r,c⟩
    exact hp i hi j hj l v
  have ab := pair a ha b hb (by omega) (by omega)
  have all (i) (hi : i ∈ S) : P i ↔ P b := by
    have c := (bounds h.inside i).2
    by_cases r : row M i < row M b
    · exact pair i hi b hb r (by omega)
    exact (pair a ha i hi (by omega) (by omega)).symm.trans ab
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

theorem height_bound (h : M ⊆ square D) {n : ℕ} (le : increasing n ≤ top M) : n ≤ D := by
  obtain ⟨f,hf⟩ := le
  let g : Fin n → Fin D := fun i => ⟨row M (f i),(bounds h _).1⟩
  have mono : StrictMono g := fun i j hij =>
    ((increasing_pair M _ _).mp ⟨hf.1 hij,(hf.2 i j).mp hij⟩).1
  simpa using Fintype.card_le_of_injective g mono.injective

end
end Patterns.Reserve
