import PatternAntichains.BlockedRows

/-! Assemble the finite marked-cell hypotheses into the anchor and
localization interfaces. No increasing-sequence estimate is an input. -/
namespace Patterns.Array
open Finset Marked
noncomputable section

variable {M : Finset Cell} {F : Frame M}

structure Pieces (F : Frame M) where
  L : ℕ
  D : ℕ
  bits : ℕ
  limit : ℕ
  positive : 0 < L
  first : F.size 1 = L
  last : F.size F.last = L
  next : 8*L ≤ F.size 2
  prev : 8*L ≤ F.size (F.last-1)
  tall : 6*L + 4*D + limit*D + 2*bits < F.size F.peak
  lo : ReverseCover M (F.endCols 1) (2*L)
  hi : ReverseCover M (F.endCols F.last) (2*L)
  left : Positions (top M)
  right : Positions (top M)
  core : Positions (top M)
  gates : Positions (top M)
  cover : ∀ i ∉ F.anchors, i ∈ F.fill ∪ left ∪ right ∪ core ∪ gates
  leftTies : ReverseCover M left (2*D)
  rightTies : ReverseCover M right (2*D)
  ordinary : Core M core D
  graph : ChainCap ordinary.E limit
  gate : Fin (top M).len → ℕ
  base : ℕ → ℕ
  bit : ∀ i ∈ gates, gate i < bits
  plus : ∀ i ∈ gates, row M i = base (gate i)+1 ∨ row M i = base (gate i)+3

variable (P : Pieces F)

def Pieces.data : AnchorData (top M) where
  row := row M
  same := same_row M
  anchors := F.anchors
  fill := F.fill
  left := P.left
  right := P.right
  core := P.core
  gates := P.gates
  cover := P.cover
  L := P.L
  D := P.D
  bits := P.bits
  chainLimit := P.limit
  Lpos := P.positive
  fillBound C hc := by
    rw [F.fill_split]
    exact fill_capacity (F.end_rows P.first P.last) P.lo P.hi hc
  leftBound _ hc := P.leftTies.capacity hc
  rightBound _ hc := P.rightTies.capacity hc
  coreBound _ hc := P.ordinary.capacity hc P.graph
  gateBound _ hc := gate_capacity P.gate P.base P.bit P.plus hc
  blocked := F.blocked
  rows i _ := F.span_subset (F.barrier_range i)
  inversion _ hi _ hj := F.inversion hi hj
  ends _ _ := F.end_block P.next P.prev
  sparse _ _ h := P.tall.trans_eq (F.sparse_block h).symm

def Pieces.bands : P.data.Bands where
  rows := rows M
  pos := F.X
  val := F.Y
  posMono := F.rmono.comp (rows M)
  valMono _ _ h := F.cmono (cols M h)
  last := F.last
  block := F.block
  anchor _ hi := (F.anchor_level hi).2
  occupied b lo hi := by
    have hb := mem_Icc.mpr ⟨lo,hi⟩
    have hr : F.start b ∈ F.span b := mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (F.pos b hb)⟩
    exact ⟨_,F.span_subset hb hr,(F.level_at hb hr).2⟩
  interior i _ lo hi := (F.zones _ (marked M i)).interior lo hi

theorem Pieces.track :
    ∃ f : Fin (height P.data) → Fin (top M).len,
      Matches (top M) (increasing (height P.data)) f ∧ ∀ t, f t ∈ F.anchors :=
  P.data.height_witness (rows M) (col M) (rise M) F.track F.track_mono
    (fun _ h => F.track_mark h)

/-- The longest chain has exactly the number of anchor rows. Every
chain attaining that length takes one mark from each such row. -/
theorem Pieces.rigid :
    increasing (height P.data) ≤ top M ∧
    (∀ n, increasing n ≤ top M → n ≤ height P.data) ∧
    ∀ C, IncreasingOn (top M) C → height P.data ≤ C.card →
      C ⊆ F.anchors ∧ C.image (row M) = F.anchors.image (row M) ∧ C.card = height P.data := by
  obtain ⟨f,hf,_⟩ := P.track
  exact ⟨⟨f,hf⟩,fun _ h => P.data.length_bound h,fun _ h => rigidity P.data h⟩

end
end Patterns.Array
