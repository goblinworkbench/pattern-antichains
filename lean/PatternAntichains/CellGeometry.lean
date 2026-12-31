import PatternAntichains.BandPlan

/-! Derive the seven encoding comparisons from the individual locations
of ties and sites, including equal ordinary columns at the hub. -/
namespace Patterns.Array
open Finset Marked Encoding
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n : ℕ} {E : Finset (Fin m × Fin n)}
variable {P : Pieces F} {B : Plan P E}

theorem Plan.left_name {i a p} (h : B.minus i a p ∨ B.plus i a p) :
    B.layout.name i p = a := B.name (h.imp And.left And.left)

theorem Plan.right_label {j b p} (h : B.low j b p ∨ B.high j b p) :
    B.layout.label j p = b := by
  unfold Plan.low Plan.high Plan.single Plan.center at h
  apply B.label
  · omega
  unfold Plan.single Plan.center
  omega

theorem Plan.site_label {i j a b p} (h : B.site i j a b p) :
    B.layout.name i p = a ∧ B.layout.label j p = b := by
  obtain ⟨lo,hi⟩ := B.site_range h.2
  exact ⟨B.name (.inr h.1), B.label ((Nat.le_add_right _ P.L).trans lo)
    (hi.trans (Nat.le_add_right _ P.L))⟩

variable (H : Cells B)
include H

theorem Cells.left_at {i p} (h : B.layout.left i p) :
    B.minus i (B.layout.name i p) p ∨ B.plus i (B.layout.name i p) p := by
  obtain ⟨a,h⟩ := H.left i p h
  rw [Plan.left_name h]
  exact h

theorem Cells.right_at {j p} (h : B.layout.right j p) :
    B.layout.label j p < P.D ∧
      (B.low j (B.layout.label j p) p ∨ B.high j (B.layout.label j p) p) := by
  obtain ⟨b,hb,h⟩ := H.right j p h
  rw [Plan.right_label h]
  exact ⟨hb,h⟩

theorem Cells.site_at {i j p} (h : B.layout.core i j p) :
    B.site i j (B.layout.name i p) (B.layout.label j p) p := by
  obtain ⟨a,b,h⟩ := H.core _ _ _ h
  rw [(Plan.site_label h).1,(Plan.site_label h).2]
  exact h

theorem Cells.left_cols {i p} (h : B.layout.left i p) :
    let a := B.layout.name i p
    B.leftStart i a ≤ col M p ∧ col M p < B.leftStart i a + 2*P.L := by
  have k := H.left_at h
  unfold Plan.minus Plan.plus at k
  dsimp only
  omega

theorem Cells.right_pair {j b p q} (h : B.layout.RightPair j b p q) :
    B.low j b p ∧ B.high j b q := by
  obtain ⟨u,v,c,d,l,t⟩ := h
  have r := ((increasing_pair M _ _).mp ⟨l,t⟩).1
  have a := (H.right_at u).2
  have f := (H.right_at v).2
  rw [c] at a
  rw [d] at f
  rcases a with a|a <;> rcases f with f|f
  · have := a.1; have := f.1; omega
  · exact ⟨a,f⟩
  · have := a.1; have := f.1; omega
  · have := a.1; have := f.1; omega

theorem Cells.geometry : Geometry B.layout := by
  constructor
  · intro i p hp
    change B.lr i ≤ row M p
    rcases H.left_at hp with h|h <;> have := h.1 <;> omega
  · intro i p q hp hq l
    have a := (H.left_cols hp).2
    have b := (H.left_cols hq).1
    have k := Nat.mul_le_mul_right (2*P.L) (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at k
    unfold Plan.leftStart at a b
    exact (val_lt M p q).mpr (.inl (by omega))
  · intro j p q hp hq l
    have r := rows M l.le
    have a := H.right_at hp
    have b := H.right_at hq
    unfold Plan.low Plan.high Plan.rightRow at a b
    omega
  · intro j p q _ _ v
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (cols M v) (B.rc j))
  · intro i j z hz
    exact (H.site_at hz).1
  · intro j b p q h i z hz e
    obtain ⟨lo,hi⟩ := H.right_pair h
    have v := B.site_range (H.site_at hz).2
    rw [e] at v
    exact ⟨(val_lt M _ _).mpr (.inl (lo.2.2.trans_le v.1)),
      (val_lt M _ _).mpr (.inl (v.2.trans_lt hi.2.1))⟩
  · intro i k j z w hz hw e l
    have r : row M z < row M w := by
      apply F.rmono.reflect_lt
      change P.bands.pos z < P.bands.pos w
      rw [hz.1,hw.1]
      omega
    have h := (H.site_at hz).2
    rw [e] at h
    exact rise M z w r (B.site_order h (H.site_at hw).2
      (Nat.lt_of_add_lt_add_left l))

end
end Patterns.Array
