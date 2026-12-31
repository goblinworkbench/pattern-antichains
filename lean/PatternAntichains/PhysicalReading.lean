import PatternAntichains.CellGeometry

/-! Read ties and sites as occupied physical cells. In particular, a
choice of locations in the full array constructs the source reading. -/
namespace Patterns.Array
open Finset Marked Encoding
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n : ℕ} {E : Finset (Fin m × Fin n)}
variable {P : Pieces F} {B : Plan P E}

def Plan.table (B : Plan P E) (S : Positions (top M)) : TableSystem (Fin m) (Fin n) where
  edge i j := (i,j) ∈ E
  left i a :=
    (∃ p ∈ S, B.layout.left i p ∧ B.minus i a p) ∧
    (∃ q ∈ S, B.layout.left i q ∧ B.plus i a q)
  right j b :=
    (∃ p ∈ S, B.layout.right j p ∧ B.low j b p) ∧
    (∃ q ∈ S, B.layout.right j q ∧ B.high j b q)
  site i j a b := ∃ z ∈ S, B.layout.core i j z ∧ B.site i j a b z

variable (H : Cells B) {S : Positions (top M)}
include H

theorem Cells.left_pair {i a p q} (h : B.layout.LeftPair i a p q) :
    B.minus i a p ∧ B.plus i a q := by
  obtain ⟨u,v,c,d,l,_⟩ := h
  have g := H.left_at u
  have f := H.left_at v
  rw [c] at g
  rw [d] at f
  change row M p < row M q at l
  rcases g with g|g <;> rcases f with f|f
  · have := g.1; have := f.1; omega
  · exact ⟨g,f⟩
  · have := g.1; have := f.1; omega
  · have := g.1; have := f.1; omega

theorem Cells.table_left (i a) :
    (B.layout.table S).left i a ↔ (B.table S).left i a := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    have e := H.left_pair h
    exact ⟨⟨p,hp,h.1,e.1⟩,q,hq,h.2.1,e.2⟩
  rintro ⟨⟨p,hp,t,u⟩,q,hq,s,v⟩
  refine ⟨p,hp,q,hq,t,s,Plan.left_name (.inl u),Plan.left_name (.inr v),?_,?_⟩
  · change row M p < row M q
    rw [u.1,v.1]
    omega
  exact (val_lt M q p).mpr (.inl (v.2.2.trans_le u.2.1))

theorem Cells.table_right (j b) :
    (B.layout.table S).right j b ↔ (B.table S).right j b := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    have e := H.right_pair h
    exact ⟨⟨p,hp,h.1,e.1⟩,q,hq,h.2.1,e.2⟩
  rintro ⟨⟨p,hp,t,u⟩,q,hq,s,v⟩
  have h : B.center j b ≤ B.single j b := Nat.le_add_right _ _
  refine ⟨p,hp,q,hq,t,s,Plan.right_label (.inl u),Plan.right_label (.inr v),?_,?_⟩
  · exact (pos_lt M _ _).mpr (.inl (by rw [u.1,v.1]; omega))
  exact (val_lt M _ _).mpr (.inl ((u.2.2.trans_le h).trans v.2.1))

theorem Cells.table_site (i j a b) :
    (B.layout.table S).site i j a b ↔ (B.table S).site i j a b := by
  constructor
  · rintro ⟨z,hz,c,u,v⟩
    have h := H.site_at c
    rw [u,v] at h
    exact ⟨z,hz,c,h⟩
  rintro ⟨z,hz,c,h⟩
  exact ⟨z,hz,c,Plan.site_label h⟩

theorem Cells.solves {x y} :
    (B.layout.table S).Solves x y ↔ (B.table S).Solves x y := by
  simp only [TableSystem.Solves,H.table_left,H.table_right,H.table_site]
  rfl

theorem Cells.source {x y} (h : (B.table univ).Solves x y) :
    ∃ f : Pick P.data E, Reading B.layout f := by
  have top_eq : pattern (top M) univ = top M :=
    eq_of_length (pattern_le _ _) (by simp)
  have chain := P.rigid.1
  have chain' : increasing (height P.data) ≤ pattern (top M) univ := top_eq.symm ▸ chain
  obtain ⟨f,hf,_⟩ := H.geometry.read chain' (H.solves.mpr h)
  exact ⟨f,hf⟩

theorem Cells.encoding {f : Pick P.data E} (hf : Reading B.layout f) :
    bottom f ≤ pattern (top M) S ↔ increasing (height P.data) ≤ pattern (top M) S ∧
      ∃ x y, (B.table S).Solves x y := by
  simp only [Encoding.encoding hf H.geometry,H.solves]

end
end Patterns.Array
