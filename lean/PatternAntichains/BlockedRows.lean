import PatternAntichains.AnchorFrame

/-! The geometric obstruction behind rigidity. Fill blocks the anchor
next to the corresponding end. All other off-diagonal marks block the
whole sparse anchor, even when most cells there are unmarked. -/
namespace Patterns.Array
open Finset Marked
open scoped Classical
noncomputable section

variable {M : Finset Cell} (F : Frame M)

def Frame.barrier (i) :=
  if EndFill F.last 1 (F.X i) (F.Y i) then 2
  else if EndFill F.last F.last (F.X i) (F.Y i) then F.last-1 else F.peak

def Frame.blocked (i) := F.span (F.barrier i)

theorem Frame.barrier_range (i) : F.barrier i ∈ Icc 1 F.last := by
  have := F.early
  have := F.late
  rw [mem_Icc,Frame.barrier]
  split_ifs <;> omega

theorem Frame.straddles {i} (hi : i ∉ F.anchors) :
    (F.X i < 2*F.barrier i ∧ 2*F.barrier i < F.Y i) ∨
    (F.Y i < 2*F.barrier i ∧ 2*F.barrier i < F.X i) := by
  have z : Zones F.last F.peak (F.X i) (F.Y i) := F.zones _ (marked M i)
  have v := (F.mem_anchor i).not.mp hi
  unfold Frame.barrier
  split_ifs with h k
  · simp only [EndFill,Band] at h
    grind
  · have := F.late
    simp only [EndFill,Band] at k
    grind
  · exact Or.inl (z.resolve_left v |>.resolve_left h |>.resolve_left k).2.2

theorem Frame.inversion {i j} (hi : i ∉ F.anchors) (hj : j ∈ F.anchors)
    (m : row M j ∈ F.blocked i) :
    (i < j ∧ (top M).perm j < (top M).perm i) ∨
    (j < i ∧ (top M).perm i < (top M).perm j) := by
  have r := F.level_at (F.barrier_range i) m
  have x : F.X j = 2*F.barrier i := r.1
  have y := (F.anchor_level hj).2.2.trans (congrArg (2*·) r.2)
  have p (a b) (l : F.X a < F.X b) : a < b :=
    (F.rmono.comp (rows M)).reflect_lt l
  have v (a b) (l : F.Y a < F.Y b) : (top M).perm a < (top M).perm b :=
    (val_lt M a b).mpr (.inl (F.cmono.reflect_lt l))
  rcases F.straddles hi with h|h
  · exact Or.inl ⟨p i j (h.1.trans_eq x.symm),v j i (y.trans_lt h.2)⟩
  · exact Or.inr ⟨p j i (x.trans_lt h.2),v i j (h.1.trans_eq y.symm)⟩

theorem Frame.end_block {L : ℕ} (a : 8*L ≤ F.size 2) (b : 8*L ≤ F.size (F.last-1))
    {i} (h : i ∈ F.fill) : 8*L ≤ (F.blocked i).card := by
  rw [Frame.blocked,F.span_card,Frame.barrier]
  split
  · exact a
  · rename_i he
    rw [if_pos ((mem_filter.mp h).2.resolve_left he)]
    exact b

theorem Frame.sparse_block {i} (h : i ∉ F.fill) : (F.blocked i).card = F.size F.peak := by
  simp only [Frame.fill,mem_filter,mem_univ,true_and,not_or] at h
  rw [Frame.blocked,F.span_card,Frame.barrier,if_neg h.1,if_neg h.2]

def Frame.endRows := F.fill.filter fun i => F.X i = 2 ∨ F.X i = 2*F.last
def Frame.endCols (b : ℕ) := F.fill.filter fun i => F.Y i = 2*b

theorem Frame.fill_split :
    F.fill = F.endRows ∪ F.endCols 1 ∪ F.endCols F.last := by
  ext i
  constructor
  · intro hi
    rcases (mem_filter.mp hi).2 with h|h
    · rcases h with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,Or.inl h.1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h.1⟩))
    · rcases h with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,Or.inr h.1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h.1⟩)
  · simp only [Frame.endRows,Frame.endCols,mem_union,mem_filter]
    rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h

theorem Frame.end_rows {L : ℕ} (a : F.size 1 = L) (b : F.size F.last = L) :
    (F.endRows.image (row M)).card ≤ 2*L := by
  have sub : F.endRows.image (row M) ⊆ F.span 1 ∪ F.span F.last := by
    have := F.early
    have := F.late
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    rcases (mem_filter.mp hi).2 with h|h
    · exact mem_union_left _ ((F.level 1 (mem_Icc.mpr (by omega)) _).mp h)
    · exact mem_union_right _ ((F.level F.last (mem_Icc.mpr (by omega)) _).mp h)
  refine (card_le_card sub).trans ((card_union_le _ _).trans_eq ?_)
  rw [F.span_card,F.span_card,a,b,two_mul]

end
end Patterns.Array
