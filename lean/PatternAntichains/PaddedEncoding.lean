import PatternAntichains.GateCells
import PatternAntichains.ReserveOccurrence

/-! A source reading can use the universal label one at each gate.
The least entry of that reading is first, so the occurrence result
for reserves applies to the actual encoded bottom. -/
namespace Patterns.Array
open Finset Marked Encoding Encoding.Slot Skew Reserve
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n : ℕ} {E : Finset (Fin m × Fin n)}
variable {P : Pieces F} {B : Plan P E}

theorem Cells.start (H : Cells B)
    (left : ∀ i, ∃ a, (B.table univ).left i a ∧ (i.val < P.bits → a = 1))
    (right : ∀ j, ∃ b, (B.table univ).right j b)
    (full : ∀ i j, (i,j) ∈ E → ∀ a b, (B.table univ).left i a →
      (B.table univ).right j b → (i.val < P.bits → a = 1) → (B.table univ).site i j a b) :
    ∃ f : Pick P.data E, Reading B.layout f := by
  choose x hx using left
  choose y hy using right
  exact H.source (x := x) (y := y) ⟨fun i => (hx i).1,hy,
    fun i j e => full i j e _ _ (hx i).1 (hy j) (hx i).2⟩

theorem Pieces.above_reserve (P : Pieces F) : P.D < height P.data := by
  have h := F.early
  have k := F.late
  have m := card_le_card (F.span_subset (b := F.peak) (mem_Icc.mpr (by omega)))
  rw [F.span_card] at m
  exact lt_of_lt_of_le (by have := P.tall; omega) m

variable {f : Pick P.data E} (h : Reading B.layout f)
include h

theorem first_anchor :
    ∃ i ∈ univ.image f, ∀ j ∈ univ.image f, j ≠ i →
      i < j ∧ (top M).perm i < (top M).perm j := by
  have a := F.early
  have b := F.late
  obtain ⟨r,hr,eq⟩ := P.bands.occupied 1 le_rfl (show 1 ≤ F.last by omega)
  have mem : r ∈ Set.range P.data.rowAt := by
    rw [AnchorData.rowAt,range_orderEmbOfFin]
    exact hr
  obtain ⟨k,rfl⟩ := mem
  let z : Fin (height P.data) := ⟨0,Nat.zero_lt_of_lt k.isLt⟩
  have least (l : Fin (height P.data)) : z ≤ l := Nat.zero_le _
  have start (l) : P.bands.pos (f (anchor l)) = 2*P.bands.block (P.data.rowAt l) ∧
      P.bands.val (f (anchor l)) = 2*P.bands.block (P.data.rowAt l) := h.bands _
  have x : P.bands.pos (f (anchor z)) ≤ 2 := by
    refine (P.bands.posMono (h.chain.1.monotone (least k))).trans_eq ?_
    exact (start k).1.trans (by rw [eq])
  have y : P.bands.val (f (anchor z)) ≤ 2 := by rwa [(start z).2,← (start z).1]
  refine ⟨_,mem_image_of_mem f (mem_univ (anchor z)),?_⟩
  intro j hj ne
  obtain ⟨s,_,rfl⟩ := mem_image.mp hj
  have later (p q : ℕ) (lo : 2 ≤ p) (hi : 2 ≤ q)
      (m : At P.bands p q (f s)) :
      f (anchor z) < f s ∧ (top M).perm (f (anchor z)) < (top M).perm (f s) := by
    have px := x.trans_lt (show 2 < P.bands.pos (f s) by rw [m.1]; omega)
    have py := y.trans_lt (show 2 < P.bands.val (f s) by rw [m.2]; omega)
    exact ⟨P.bands.posMono.reflect_lt px,(val_lt M _ _).mpr (.inl (F.cmono.reflect_lt py))⟩
  have lu (i) : 2 ≤ B.layout.lu i := by have := B.layout.leftGap i; omega
  have ru (j) : 2 ≤ B.layout.ru j := by have := B.layout.rightGap j; omega
  cases s with
  | anchor l =>
    have e : z < l := (least l).lt_of_ne (fun e => ne (by rw [e]))
    exact ⟨h.chain.1 e,(h.chain.2 z l).mp e⟩
  | lp i => exact later _ _ (B.layout.leftGap i).1 (lu i) (h.ltie i).1
  | lq i => exact later _ _ (B.layout.leftGap i).1 (lu i) (h.ltie i).2.1
  | rp j => exact later _ _ (B.layout.rightGap j).1 (ru j) (h.rtie j).1
  | rq j => exact later _ _ (B.layout.rightGap j).1 (ru j) (h.rtie j).2.1
  | site e => exact later _ _ (B.layout.leftGap e.val.1).1 (ru e.val.2) (h.link e).1

theorem bottom_linked : Linked (bottom f) univ := by
  obtain ⟨i,hi,minimum⟩ := first_anchor h
  let S := univ.image f
  let g : Fin (bottom f).len → Fin (top M).len := S.orderEmbOfFin rfl
  have hg : Matches (top M) (bottom f) g := matches_pattern _ _
  have occ : i ∈ Set.range g := by
    unfold g
    rw [range_orderEmbOfFin]
    exact hi
  obtain ⟨a,rfl⟩ := occ
  apply linked_minimum (a := a)
  intro j ne
  have m := minimum (g j) (orderEmbOfFin_mem _ _ _) (hg.1.injective.ne ne)
  exact ⟨hg.1.lt_iff_lt.mp m.1,(hg.2 _ _).mpr m.2⟩

theorem padded_encoding (H : Cells B) {π : Pattern} (p : Padding P.D (top M) π)
    {S : Positions (top M)} {R : Positions π} (sel : p.Picks S R) :
    bottom f ≤ pattern π R ↔ increasing (height P.data) ≤ pattern (top M) S ∧
      ∃ x y, (B.table S).Solves x y :=
  (p.occurrence sel P.above_reserve h.height_le (bottom_linked h)).trans (H.encoding h)

end
end Patterns.Array
