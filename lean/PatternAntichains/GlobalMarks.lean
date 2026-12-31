import PatternAntichains.GridFill
import PatternAntichains.GridBands

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- Diagonal rectangles, the two neighbouring rectangles at a sparse
join, and a thin guide for the unselected top. -/
def Blueprint.Anchor (z : Cell) :=
  (∃ b ∈ Icc 1 B.last, ∃ i < B.height b, z = (B.r b+i,B.c b+4*i)) ∨
  (∃ t ∈ B.diag, ∃ u ∈ B.diag, B.idx t = B.idx u ∧
    (t = u ∨ t.r+t.height = u.r ∨ u.r+u.height = t.r) ∧ t.onRow z.1 ∧ u.onCol z.2)

def Blueprint.Fill (z : Cell) :=
  ∃ b, B.End b ∧ ((B.X.code z.1 = 2*b ∧ Band B.last (B.Y.code z.2)) ∨
    ∃ t ∈ B.boxes b, t.inside z)

def Blueprint.paint (z : Cell) := B.Anchor z ∨ B.Fill z ∨ B.Work z
def Blueprint.M := (range B.X.total ×ˢ range B.Y.total).filter B.paint

theorem Blueprint.guide_code {b i} (h : b ∈ Icc 1 B.last) (hi : i < B.height b) :
    B.Y.code (B.c b + 4*i) = 2*b := by
  apply (B.clevel h _).mpr
  have ub : 4*B.height b ≤ B.width b := by
    rw [height,width,← mul_assoc,mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left _ (B.four b)
  omega

theorem Blueprint.anchor_diag {z} (h : B.Anchor z) :
    Diagonal B.last (B.X.code z.1) (B.Y.code z.2) := by
  rcases h with ⟨b,hb,i,hi,rfl⟩|⟨t,ht,u,hu,e,_,r,c⟩
  · exact ⟨b,hb,(B.rlevel hb _).mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩,
      B.guide_code hb hi⟩
  exact ⟨_,(B.member ht).1,B.row_code ht _ r,(B.col_code hu _ c).trans (by rw [e])⟩

theorem Blueprint.fill_zone {z} (h : B.Fill z) :
    ∃ b, B.End b ∧ EndFill B.last b (B.X.code z.1) (B.Y.code z.2) := by
  obtain ⟨b,e,p⟩ := h
  refine ⟨b,e,?_⟩
  rcases p with p|⟨t,ht,r,w,c,y⟩
  · exact .inl p
  obtain ⟨_,_,a,d⟩ := B.box_codes e ht
  exact .inr ⟨d _ ⟨c,y⟩,a _ ⟨r,w⟩⟩

theorem Blueprint.work_zone {z} (h : B.Work z) :
    ∃ s u, B.Front s ∧ B.Back u ∧ B.Zone s u z := by
  rcases h with ⟨i,t⟩|⟨j,t⟩|⟨e,_,t⟩|⟨i,t⟩
  · exact ⟨_,_,B.ls_ok _,B.lu_ok _,B.left_zone t⟩
  · exact ⟨_,_,B.rs_ok _,B.ru_ok _,B.right_zone t⟩
  · exact ⟨_,_,B.ls_ok _,B.ru_ok _,B.site_zone t⟩
  exact ⟨_,_,B.ls_ok _,B.ru_ok _,B.chunk_zone t⟩

theorem Blueprint.zones {z} (h : B.paint z) :
    Zones B.last B.peak (B.X.code z.1) (B.Y.code z.2) := by
  rcases h with h|h|h
  · exact .inl (B.anchor_diag h)
  · obtain ⟨b,rfl|rfl,e⟩ := B.fill_zone h
    · exact .inr (.inl e)
    exact .inr (.inr (.inl e))
  obtain ⟨s,u,⟨a,b⟩,⟨c,d⟩,p,q⟩ := B.work_zone h
  have := B.early
  have := B.late
  exact .inr (.inr (.inr ⟨⟨s,a,by omega,p⟩,⟨u,by omega,d,q⟩,by omega,by omega⟩))

theorem Blueprint.extent {z} (h : B.paint z) : z.1 < B.X.total ∧ z.2 < B.Y.total := by
  have v := B.zones h
  have := B.early
  have := B.late
  have bounds : B.X.code z.1 < 2*B.last+1 ∧ B.Y.code z.2 < 2*B.last+1 := by
    simp only [Zones,Diagonal,EndFill,Band,mem_Icc] at v
    grind
  exact ⟨B.X.bound bounds.1 rfl,B.Y.bound bounds.2 rfl⟩

theorem Blueprint.mark {z} : z ∈ B.M ↔ B.paint z := by
  simp only [M,mem_filter,mem_product,mem_range]
  exact and_iff_right_of_imp B.extent

theorem Blueprint.work_at {s u z} (hz : z ∈ B.M) (h : B.Zone s u z) : B.Work z := by
  rcases B.mark.mp hz with a|f|w
  · obtain ⟨_,_,e,_⟩ := B.anchor_diag a
    have := h.1
    omega
  · obtain ⟨_,_,e⟩ := B.fill_zone f
    have := h.1
    have := h.2
    unfold EndFill at e
    rcases e with e|e <;> omega
  exact w

def Blueprint.frame : Frame B.M where
  last := B.last
  peak := B.peak
  early := B.early
  late := B.late
  rb := B.X.code
  cb := B.Y.code
  rmono := B.X.mono
  cmono := B.Y.mono
  start := B.r
  first := B.c
  size := B.height
  pos b _ := Nat.mul_pos (B.cp b) (B.up b)
  level _ h t := (B.rlevel h t).trans mem_Ico.symm
  strip _ h _ k := B.guide_code h k
  guide b h i k := B.mark.mpr (.inl (.inl ⟨b,h,i,k,rfl⟩))
  zones _ h := B.zones (B.mark.mp h)

def Blueprint.tiles : Tiles B.frame where
  nr := B.X.total
  nc := B.Y.total
  bounds _ h := B.extent (B.mark.mp h)
  diag := B.diag
  id := B.idx
  wide t h := by
    obtain ⟨b,_,k,_,rfl⟩ := B.mem_diag.mp h
    exact B.four b
  number _ h := (B.member h).1
  rowCode _ h := B.row_code h
  colCode _ h := B.col_code h
  rows _ h := B.rows h
  cols _ h := B.cols h
  order _ h _ g _ _ p q l := B.ordered h g p q l
  next _ h _ g _ p q := B.join h g p q

theorem Blueprint.fill_cover_at {b} (i) (hi : i ∈ B.frame.endCols b) :
    ∃ t ∈ B.boxes b, t.inside (cell B.M i) := by
  obtain ⟨h,e⟩ := mem_filter.mp hi
  change B.Y.code (cell B.M i).2 = 2*b at e
  have x : Band B.last (B.X.code (cell B.M i).1) := by
    have v := (mem_filter.mp h).2
    change EndFill B.last 1 (B.X.code (cell B.M i).1) (B.Y.code (cell B.M i).2) ∨
      EndFill B.last B.last (B.X.code (cell B.M i).1) (B.Y.code (cell B.M i).2) at v
    rcases v with (⟨_,_,_,_,f⟩|⟨_,g⟩)|(⟨_,_,_,_,f⟩|⟨_,g⟩) <;> first | exact g | omega
  obtain ⟨_,_,_,f⟩ := x
  rcases B.mark.mp (marked B.M i) with a|⟨d,g,p|p⟩|w
  · obtain ⟨_,_,q,_⟩ := B.anchor_diag a
    omega
  · omega
  · obtain ⟨t,ht,hz⟩ := p
    have eq := (B.box_codes g ht).2.2.2 _ ⟨hz.2.2.1,hz.2.2.2⟩
    rw [show b = d by omega]
    exact ⟨t,ht,hz⟩
  obtain ⟨_,_,_,_,_,q⟩ := B.work_zone w
  omega

end
end Patterns.Array
