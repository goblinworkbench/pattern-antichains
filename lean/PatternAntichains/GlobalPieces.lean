import PatternAntichains.GlobalMarks

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def Blueprint.part (q : Cell → Prop) : Positions (top B.M) :=
  univ.filter fun p => q (cell B.M p)

theorem Blueprint.part_mem {q i} : i ∈ B.part q ↔ q (cell B.M i) := by simp [part]

theorem Blueprint.band_rows {s t} (a : B.Front s) (h : s < t) :
    B.x s + 2*B.D ≤ B.x t := by
  have := B.late
  have := B.x_order a.1 (show s+2 ≤ B.last by have := a.2; omega) h
  have := B.row_room
  omega

theorem Blueprint.band_cols {s t} (a : B.Back s) (h : s < t) :
    B.y s + B.W ≤ B.y t := by
  have := B.early
  exact B.y_order (by have := a.1; omega) a.2 h

def Blueprint.ties {d} (p : Fin d → Cell → Prop) (s u : Fin d → ℕ)
    (a : ∀ i, B.Front (s i)) (b : ∀ i, B.Back (u i))
    (rev : ∀ i j, i ≠ j → s i < s j ∧ u j < u i ∨ s j < s i ∧ u i < u j)
    (bounds : ∀ i z, p i z → B.x (s i) ≤ z.1 ∧ z.1 < B.x (s i)+2*B.D ∧ B.Zone (s i) (u i) z) :
    ReverseCover B.M (B.part (fun z => ∃ i, p i z)) (2*B.D) :=
  let t : Fin d → Rect := fun i => ⟨B.x (s i),B.y (u i),2*B.D,B.W⟩
  { boxes := univ.image t
    cover := by
      intro i hi
      obtain ⟨k,hk⟩ := B.part_mem.mp hi
      obtain ⟨l,r,_,e⟩ := bounds _ _ hk
      have := B.early
      have := (b k).1
      exact ⟨_,mem_image_of_mem t (mem_univ k),l,r,(B.ylevel (by omega) (b k).2 _).mp e⟩
    small := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact le_rfl
    order := by
      intro v hv w hw ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      rcases rev i j (fun e => ne (by rw [e])) with h|h
      · exact .inl ⟨B.band_rows (a i) h.1,B.band_cols (b j) h.2⟩
      exact .inr ⟨B.band_rows (a j) h.1,B.band_cols (b i) h.2⟩ }

def Blueprint.leftTies : ReverseCover B.M (B.part B.Left) (2*B.D) :=
  B.ties B.Ltie B.ls B.lu B.ls_ok B.lu_ok (by
    intro i j ne
    unfold ls lu
    omega) (by
      intro i z h
      have v := B.left_zone h
      obtain ⟨a,⟨ha,_⟩,q⟩ := h
      refine ⟨?_,?_,v⟩ <;> unfold lr at q <;> rcases q with q|q <;> omega)

def Blueprint.rightTies : ReverseCover B.M (B.part B.Right) (2*B.D) :=
  B.ties B.Rtie B.rs B.ru B.rs_ok B.ru_ok (by
    intro i j ne
    unfold rs ru
    omega) (by
      intro j z h
      have v := B.right_zone h
      obtain ⟨b,hb,_,q⟩ := h
      refine ⟨?_,?_,v⟩ <;> unfold rrow rr at q <;> rcases q with q|q <;> omega)

def Blueprint.base (i : ℕ) := B.x (2+i)
def Blueprint.startCol (j : ℕ) := B.y (3+2*m+n+j)

theorem Blueprint.ord_info (p : Fin (top B.M).len) :
    ∃ e : ℕ × ℕ, ∃ a, p ∈ B.part B.Ordinary →
      e ∈ B.edges ∧ a < B.D ∧ row B.M p = B.base e.1 + 2*a+1 ∧
      B.startCol e.2 ≤ col B.M p ∧ col B.M p < B.startCol e.2+B.W := by
  by_cases h : p ∈ B.part B.Ordinary
  · obtain ⟨⟨i,j⟩,he,u⟩ := B.part_mem.mp h
    have v := B.site_zone u
    obtain ⟨a,ha,b,hb,e⟩ := u
    have := B.early
    have := (B.ru_ok j).1
    refine ⟨(i.val,j.val),a,fun _ => ⟨mem_image_of_mem (fun t : Fin m × Fin n =>
      (t.1.val,t.2.val)) he,ha,congrArg Prod.fst e,?_⟩⟩
    exact (B.ylevel (by omega) (B.ru_ok j).2 _).mp v.2
  exact ⟨(0,0),0,fun k => (h k).elim⟩

def Blueprint.ordinary : Core B.M (B.part B.Ordinary) B.D := by
  choose e a h using B.ord_info
  refine { E := B.edges, edge := e, label := a, base := B.base, low := B.startCol,
           high := fun j => B.startCol j+B.W, valid := fun p hp => (h p hp).1,
           small := fun p hp => (h p hp).2.1, plus := fun p hp => (h p hp).2.2.1,
           slot := fun p hp => (h p hp).2.2.2, rows := ?_, cols := ?_ }
  · intro u hu v hv lt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact B.band_rows (B.ls_ok i.1) (Nat.add_lt_add_left lt _)
  intro u hu v hv lt
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact B.band_cols (B.ru_ok i.2) (Nat.add_lt_add_left lt _)

theorem Blueprint.gate_info (p : Fin (top B.M).len) :
    ∃ i, p ∈ B.part B.Gates → i < l ∧
      (row B.M p = B.base i+1 ∨ row B.M p = B.base i+3) := by
  by_cases h : p ∈ B.part B.Gates
  · obtain ⟨i,a,b,⟨ha,_⟩,_,u,_⟩ := B.part_mem.mp h
    refine ⟨i.val,fun _ => ⟨i.isLt,?_⟩⟩
    change row B.M p = B.base i.val + 2*a+1 at u
    omega
  exact ⟨0,fun k => (h k).elim⟩

def Blueprint.pieces : Pieces B.frame := by
  choose g h using B.gate_info
  have a := B.early
  have b := B.late
  refine {
    L := B.L, D := B.D, bits := l, limit := B.limit, positive := B.pos,
    first := (B.end_dim (.inl rfl)).1, last := (B.end_dim (.inr rfl)).1,
    next := ?_, prev := ?_, tall := B.tall,
    lo := B.fillCover (.inl rfl) B.fill_cover_at, hi := B.fillCover (.inr rfl) B.fill_cover_at,
    left := B.part B.Left, right := B.part B.Right, core := B.part B.Ordinary,
    gates := B.part B.Gates, cover := ?_, leftTies := B.leftTies, rightTies := B.rightTies,
    ordinary := B.ordinary, graph := longest_cap B.edges, gate := g, base := B.base,
    bit := fun p hp => (h p hp).1, plus := fun p hp => (h p hp).2 }
  · change 8*B.L ≤ B.height 2
    rw [height,count,if_neg (by omega),u,if_pos (Or.inl rfl),one_mul]
  · change 8*B.L ≤ B.height (B.last-1)
    rw [height,count,if_neg (by omega),u,if_pos (Or.inr rfl),one_mul]
  intro i hi
  simp only [mem_union,part_mem]
  rcases B.mark.mp (marked B.M i) with d|f|w
  · exact (hi ((B.frame.mem_anchor i).mpr (B.anchor_diag d))).elim
  · left; left; left; left
    obtain ⟨_,e|e,hf⟩ := B.fill_zone f <;> subst_vars
    · exact mem_filter.mpr ⟨mem_univ _,.inl hf⟩
    exact mem_filter.mpr ⟨mem_univ _,.inr hf⟩
  unfold Work at w
  tauto

def Blueprint.plan : Plan B.pieces B.E where
  count := rfl
  neighbor := B.adj
  lr := B.lr
  lc := B.lc
  rr := B.rr
  rc := B.rc
  chunks := B.chunks

end
end Patterns.Array
