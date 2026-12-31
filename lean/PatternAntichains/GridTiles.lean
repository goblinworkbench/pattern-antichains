import PatternAntichains.Blueprint

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def Blueprint.tile (b k : ℕ) : Rect :=
  ⟨B.r b+k*B.u b,B.c b+k*B.v b,B.u b,B.v b⟩

def Blueprint.diag : Finset Rect :=
  (Icc 1 B.last).biUnion fun b => (range (B.count b)).image (B.tile b)

theorem Blueprint.mem_diag {t} :
    t ∈ B.diag ↔ ∃ b ∈ Icc 1 B.last, ∃ k < B.count b, B.tile b k = t := by
  simp [diag]

def Blueprint.idx (t : Rect) := B.X.code t.r / 2

theorem Blueprint.tile_row {b k} (hb : b ∈ Icc 1 B.last) (hk : k < B.count b)
    {r} (h : (B.tile b k).onRow r) : B.X.code r = 2*b := by
  apply (B.rlevel hb _).mpr
  simp only [Rect.onRow,tile] at h
  unfold height
  have := Ruler.offset (u := B.u b) hk
  omega

theorem Blueprint.tile_col {b k} (hb : b ∈ Icc 1 B.last) (hk : k < B.count b)
    {c} (h : (B.tile b k).onCol c) : B.Y.code c = 2*b := by
  apply (B.clevel hb _).mpr
  simp only [Rect.onCol,tile] at h
  unfold width
  have := Ruler.offset (u := B.v b) hk
  omega

theorem Blueprint.index {b k} (hb : b ∈ Icc 1 B.last) (hk : k < B.count b) :
    B.idx (B.tile b k) = b := by
  rw [idx,B.tile_row hb hk ⟨le_rfl,Nat.lt_add_of_pos_right (B.up b)⟩]
  omega

theorem Blueprint.member {t} (h : t ∈ B.diag) :
    B.idx t ∈ Icc 1 B.last ∧ ∃ k < B.count (B.idx t), B.tile (B.idx t) k = t := by
  obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp h
  rw [B.index hb hk]
  exact ⟨hb,k,hk,rfl⟩

theorem Blueprint.tile_size {t} (h : t ∈ B.diag) :
    B.L ≤ t.height ∧ t.height * B.L ≤ t.width := by
  obtain ⟨b,_,k,_,rfl⟩ := B.mem_diag.mp h
  exact ⟨(B.row_size b).1,B.col_size b⟩

theorem Blueprint.row_code {t} (h : t ∈ B.diag) (r) (a : t.onRow r) :
    B.X.code r = 2*B.idx t := by
  obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp h
  rw [B.index hb hk]
  exact B.tile_row hb hk a

theorem Blueprint.col_code {t} (h : t ∈ B.diag) (c) (a : t.onCol c) :
    B.Y.code c = 2*B.idx t := by
  obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp h
  rw [B.index hb hk]
  exact B.tile_col hb hk a

theorem Blueprint.rows {r} (hr : r < B.X.total) :
    Band B.last (B.X.code r) ∨ ∃ t ∈ B.diag, t.onRow r := by
  rcases B.axis_cases hr with h|⟨b,hb,e⟩
  · exact .inl h
  obtain ⟨a,c⟩ := (B.rlevel hb r).mp e
  obtain ⟨k,hk,p⟩ := Ruler.split (n := B.count b) (B.up b) a c
  exact .inr ⟨_,B.mem_diag.mpr ⟨b,hb,k,hk,rfl⟩,p⟩

theorem Blueprint.cols {c} (hc : c < B.Y.total) :
    Band B.last (B.Y.code c) ∨ ∃ t ∈ B.diag, t.onCol c := by
  rcases B.axis_cases hc with h|⟨b,hb,e⟩
  · exact .inl h
  obtain ⟨a,d⟩ := (B.clevel hb c).mp e
  obtain ⟨k,hk,p⟩ := Ruler.split (n := B.count b) (B.vp b) a d
  exact .inr ⟨_,B.mem_diag.mpr ⟨b,hb,k,hk,rfl⟩,p⟩

theorem Blueprint.ordered {t u} (ht : t ∈ B.diag) (hu : u ∈ B.diag)
    {r s} (p : t.onRow r) (q : u.onRow s) (lt : r < s) :
    t = u ∨ t.c + t.width ≤ u.c := by
  have e := B.X.mono lt.le
  rw [B.row_code ht _ p,B.row_code hu _ q] at e
  rcases (show B.idx t ≤ B.idx u by omega).eq_or_lt with eq|l
  · obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp ht
    obtain ⟨a,ha,j,hj,rfl⟩ := B.mem_diag.mp hu
    rw [B.index hb hk,B.index ha hj] at eq
    subst a
    simp only [Rect.onRow,tile] at p q
    rcases lt_trichotomy k j with h|h|h
    · right
      simp only [tile]
      have := Ruler.offset (u := B.v b) h
      omega
    · exact .inl (by rw [h])
    have := Ruler.offset (u := B.u b) h
    omega
  right
  have tw : 0 < t.width := by
    obtain ⟨b,_,k,_,rfl⟩ := B.mem_diag.mp ht
    exact B.vp b
  have uw : 0 < u.width := by
    obtain ⟨b,_,k,_,rfl⟩ := B.mem_diag.mp hu
    exact B.vp b
  have d := B.Y.mono.reflect_lt (show B.Y.code (t.c+t.width-1) < B.Y.code u.c by
    rw [B.col_code ht _ (by unfold Rect.onCol; omega),
      B.col_code hu _ (by unfold Rect.onCol; omega)]
    omega)
  omega

theorem Blueprint.join {t u} (ht : t ∈ B.diag) (hu : u ∈ B.diag)
    {c} (p : t.onCol c) (q : u.onCol (c+1)) :
    t = u ∨ (B.idx t = B.peak ∧ B.idx u = B.peak ∧ t.r+t.height = u.r) ∨
    (B.idx t = 1 ∧ B.idx u = 2) ∨ (B.idx t = B.last-1 ∧ B.idx u = B.last) := by
  obtain ⟨b,hb,k,hk,rfl⟩ := B.mem_diag.mp ht
  obtain ⟨a,ha,j,hj,rfl⟩ := B.mem_diag.mp hu
  rw [B.index hb hk,B.index ha hj]
  have e := B.tile_col hb hk p
  have f := B.tile_col ha hj q
  have le := B.Y.mono (show c ≤ c+1 by omega)
  have h := mem_Icc.mp hb
  have g := mem_Icc.mp ha
  by_cases eq : b = a
  · subst a
    simp only [Rect.onCol,tile] at p q
    rcases lt_trichotomy k j with l|l|l
    · have adj : j = k+1 := by
        by_contra bad
        have w := Ruler.offset (u := B.v b) (show k+1 < j by omega)
        rw [Nat.add_mul,one_mul] at w
        have := B.vp b
        omega
      subst j
      have ep : b = B.peak := by
        by_contra ne
        rw [count,if_neg ne] at hj
        omega
      exact .inr (.inl ⟨ep,ep,by simp [tile,add_mul,add_assoc]⟩)
    · exact .inl (by rw [l])
    have := Ruler.offset (u := B.v b) l
    omega
  have adj : a = b+1 := by
    by_contra ne
    have ba : b+1 ∈ Icc 1 B.last := mem_Icc.mpr (by omega)
    have mid := (B.clevel ba (B.c (b+1))).mpr
      ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.mul_pos (B.cp _) (B.vp _))⟩
    have u := B.Y.mono.reflect_lt (show B.Y.code c < B.Y.code (B.c (b+1)) by omega)
    have v := B.Y.mono.reflect_lt (show B.Y.code (B.c (b+1)) < B.Y.code (c+1) by omega)
    omega
  by_cases mid : 2 ≤ b ∧ b+2 ≤ B.last
  · have wp : 0 < B.W := Nat.mul_pos (by have := B.big; omega) (Nat.succ_pos _)
    have z := (B.ylevel mid.1 mid.2 (B.y b)).mpr ⟨le_rfl,Nat.lt_add_of_pos_right wp⟩
    have u := B.Y.mono.reflect_lt (show B.Y.code c < B.Y.code (B.y b) by omega)
    have v := B.Y.mono.reflect_lt (show B.Y.code (B.y b) < B.Y.code (c+1) by omega)
    omega
  exact .inr (.inr (by omega))

end
end Patterns.Array
