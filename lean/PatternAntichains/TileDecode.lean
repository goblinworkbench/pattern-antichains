import PatternAntichains.TileHits
import PatternAntichains.ReserveLength

/-! Boundary turns at every row and column. The sparse off-diagonal
columns and the end fill handle the three exceptional kinds of joins. -/
namespace Patterns.Array
open Finset Marked
noncomputable section

variable {M : Finset Cell} {F : Frame M} {T : Tiles F} {S : Positions (top M)}
variable (H : Hits T S)
include H

theorem Hits.row_turn {r s} (l : r < s) (hs : s < T.nr) :
    ∃ a ∈ S, ∃ b ∈ S, row M a = r ∧ row M b = s ∧ col M a ≤ col M b := by
  have hr := l.trans hs
  have ord := F.rmono l.le
  rcases T.rows r hr with h|⟨t,ht,tr⟩ <;> rcases T.rows s hs with k|⟨u,hu,us⟩
  · obtain ⟨a,ha,ra,ca⟩ := (H.rowFill r hr h).1
    obtain ⟨b,hb,rb,cb⟩ := (H.rowFill s hs k).2
    have := F.early
    have := F.late
    exact ⟨a,ha,b,hb,ra,rb,(F.cmono.reflect_lt (show F.cb (col M a) < F.cb (col M b)
      by rw [ca,cb]; omega)).le⟩
  · obtain ⟨a,ha,ra,ca⟩ := (H.rowFill r hr h).1
    obtain ⟨b,hb,rb,cb⟩ := H.first_col hu us
    obtain ⟨_,_,_,_⟩ := h
    rw [T.rowCode _ hu _ us] at ord
    exact ⟨a,ha,b,hb,ra,rb,(F.cmono.reflect_lt (show F.cb (col M a) < F.cb (col M b)
      by rw [ca,cb]; omega)).le⟩
  · obtain ⟨a,ha,ra,ca⟩ := H.first_col ht tr
    obtain ⟨b,hb,rb,cb⟩ := (H.rowFill s hs k).2
    obtain ⟨_,_,_,_⟩ := k
    rw [T.rowCode _ ht _ tr] at ord
    exact ⟨a,ha,b,hb,ra,rb,(F.cmono.reflect_lt (show F.cb (col M a) < F.cb (col M b)
      by rw [ca,cb]; omega)).le⟩
  obtain ⟨a,ha,ra,_,ca⟩ := (H.rowStrip _ ht _ tr).1
  obtain ⟨b,hb,rb,cb,_⟩ := (H.rowStrip _ hu _ us).2
  have := T.wide _ ht
  have := T.wide _ hu
  refine ⟨a,ha,b,hb,ra,rb,?_⟩
  rcases T.order _ ht _ hu _ _ tr us l with rfl|v <;> omega

theorem Hits.col_turn {c} (hs : c+1 < T.nc) :
    ∃ a ∈ S, ∃ b ∈ S, col M a = c ∧ col M b = c+1 ∧ row M b ≤ row M a := by
  have hc : c < T.nc := by omega
  rcases T.cols c hc with h|⟨t,ht,tc⟩ <;> rcases T.cols (c+1) hs with k|⟨u,hu,us⟩
  · obtain ⟨a,ha,ca,ra⟩ := (H.colFill c hc h).2
    obtain ⟨b,hb,cb,rb⟩ := (H.colFill _ hs k).1
    have := F.early
    have := F.late
    exact ⟨a,ha,b,hb,ca,cb,(F.rmono.reflect_lt (show F.rb (row M b) < F.rb (row M a)
      by rw [ra,rb]; omega)).le⟩
  · obtain ⟨a,ha,ca,ra⟩ := (H.colFill c hc h).2
    obtain ⟨b,hb,cb,rb⟩ := H.last_row hu us
    have := T.colCode _ hu _ us
    have d := (mem_Icc.mp (T.number _ hu)).2
    by_cases e : T.id u = F.last
    · -- The last anchor starts strictly after its neighbor, beyond every band.
      obtain ⟨_,_,_,g⟩ := h
      have before : ∃ r, F.cb r = 2*(F.last-1) := by
        have a := F.early
        have b := F.late
        have f : F.last-1 ∈ Icc 1 F.last := mem_Icc.mpr (by omega)
        exact ⟨_,F.strip _ f 0 (F.pos _ f)⟩
      obtain ⟨r,v⟩ := before
      have a := F.early
      have b := F.late
      rcases le_or_gt r c with l|l
      · have := F.cmono l
        omega
      · have := F.cmono (show c+1 ≤ r from l)
        omega
    exact ⟨a,ha,b,hb,ca,cb,(F.rmono.reflect_lt (show F.rb (row M b) < F.rb (row M a)
      by rw [ra,rb]; omega)).le⟩
  · obtain ⟨a,ha,ca,ra⟩ := H.last_row ht tc
    obtain ⟨b,hb,cb,rb⟩ := (H.colFill _ hs k).1
    have := T.colCode _ ht _ tc
    have d := (mem_Icc.mp (T.number _ ht)).1
    by_cases e : T.id t = 1
    · obtain ⟨_,_,_,g⟩ := k
      have a := F.early
      have b := F.late
      have f : 2 ∈ Icc 1 F.last := mem_Icc.mpr (by omega)
      have v := F.strip 2 f 0 (F.pos _ f)
      rcases le_or_gt (F.first 2+4*0) c with l|l
      · have := F.cmono l
        omega
      · have := F.cmono (show c+1 ≤ F.first 2+4*0 from l)
        omega
    exact ⟨a,ha,b,hb,ca,cb,(F.rmono.reflect_lt (show F.rb (row M b) < F.rb (row M a)
      by rw [ra,rb]; omega)).le⟩
  rcases T.next _ ht _ hu _ tc us with rfl|⟨p,q,v⟩|⟨p,q⟩|⟨p,q⟩
  · obtain ⟨a,ha,ca,ra,_⟩ := (H.colStrip _ ht _ tc).2
    obtain ⟨b,hb,cb,_,rb⟩ := (H.colStrip _ ht _ us).1
    exact ⟨a,ha,b,hb,ca,cb,by omega⟩
  · obtain ⟨a,ha,ca,ra,_⟩ := (H.off _ ht _ hu p q v).1 _ tc
    obtain ⟨b,hb,cb,_,rb⟩ := (H.off _ ht _ hu p q v).2 _ us
    exact ⟨a,ha,b,hb,ca,cb,by omega⟩
  · obtain ⟨a,ha,ca,x,_,_,ra⟩ := H.endFill _ ht (.inl p) _ tc
    obtain ⟨b,hb,cb,rb⟩ := H.last_row hu us
    exact ⟨a,ha,b,hb,ca,cb,(F.rmono.reflect_lt (show F.rb (row M b) < F.rb (row M a)
      by rw [ra,rb,q]; omega)).le⟩
  · obtain ⟨a,ha,ca,ra⟩ := H.last_row ht tc
    obtain ⟨b,hb,cb,x,_,_,rb⟩ := H.endFill _ hu (.inr q) _ us
    exact ⟨a,ha,b,hb,ca,cb,(F.rmono.reflect_lt (show F.rb (row M b) < F.rb (row M a)
      by rw [ra,rb,p]; omega)).le⟩

theorem Hits.witnesses : Witnesses M S := by
  have r (i) : row M i < T.nr := (T.bounds _ (marked M i)).1
  have c (i) : col M i < T.nc := (T.bounds _ (marked M i)).2
  refine ⟨fun i _ _ h => H.row_hits (h.trans_lt (r i)),
    fun i _ _ h => H.col_hits (h.trans_lt (c i)),
    fun i _ j _ h => H.row_turn (by omega) (r j),?_⟩
  intro i _ j _ e
  rw [← e]
  exact H.col_turn (e.trans_lt (c j))

omit H in
theorem decode_padded {D : ℕ} {π : Pattern} (T : Tiles F) (p : Reserve.Padding D (top M) π) :
    Set.InjOn (pattern π) {R | ∃ S, Hits T S ∧ p.Picks S R} :=
  p.injective (F := {S | Hits T S}) (fun _ h _ k =>
    Marked.decode M (Hits.witnesses h) (Hits.witnesses k))

end
end Patterns.Array
