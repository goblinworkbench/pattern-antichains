import PatternAntichains.ArrayRigidity

/-! The coverage tests in §8. A tile is a full anchor or one diagonal
tile of the sparse anchor. Its witnesses are individual selected cells. -/
namespace Patterns.Array
open Finset Marked
noncomputable section

def Rect.onRow (t : Rect) (r : ℕ) := t.r ≤ r ∧ r < t.r + t.height
def Rect.onCol (t : Rect) (c : ℕ) := t.c ≤ c ∧ c < t.c + t.width

variable {M : Finset Cell} {F : Frame M}

/-- Coordinate partition data alone, independent of the selected set.
The two exceptional adjacent anchor pairs have no intervening band. -/
structure Tiles (F : Frame M) where
  nr : ℕ
  nc : ℕ
  bounds : ∀ z ∈ M, z.1 < nr ∧ z.2 < nc
  diag : Finset Rect
  id : Rect → ℕ
  wide : ∀ t ∈ diag, 4*t.height ≤ t.width
  number : ∀ t ∈ diag, id t ∈ Icc 1 F.last
  rowCode : ∀ t ∈ diag, ∀ r, t.onRow r → F.rb r = 2*id t
  colCode : ∀ t ∈ diag, ∀ c, t.onCol c → F.cb c = 2*id t
  rows : ∀ r < nr, Band F.last (F.rb r) ∨ ∃ t ∈ diag, t.onRow r
  cols : ∀ c < nc, Band F.last (F.cb c) ∨ ∃ t ∈ diag, t.onCol c
  order : ∀ t ∈ diag, ∀ u ∈ diag, ∀ r s, t.onRow r → u.onRow s → r < s →
    t = u ∨ t.c + t.width ≤ u.c
  next : ∀ t ∈ diag, ∀ u ∈ diag, ∀ c, t.onCol c → u.onCol (c+1) →
    t = u ∨ (id t = F.peak ∧ id u = F.peak ∧ t.r+t.height = u.r) ∨
    (id t = 1 ∧ id u = 2) ∨ (id t = F.last-1 ∧ id u = F.last)

def RowAt (M : Finset Cell) (S : Positions (top M)) (r : ℕ) (p : ℕ → Prop) :=
  ∃ i ∈ S, row M i = r ∧ p (col M i)
def ColAt (M : Finset Cell) (S : Positions (top M)) (c : ℕ) (p : ℕ → Prop) :=
  ∃ i ∈ S, col M i = c ∧ p (row M i)

structure Hits (T : Tiles F) (S : Positions (top M)) : Prop where
  rowStrip : ∀ t ∈ T.diag, ∀ r, t.onRow r →
    RowAt M S r (fun c => t.c ≤ c ∧ c < t.c+t.height) ∧
    RowAt M S r (fun c => t.c+t.width ≤ c+t.height ∧ c < t.c+t.width)
  colStrip : ∀ t ∈ T.diag, ∀ c, t.onCol c →
    ColAt M S c (fun r => t.r ≤ r ∧ r < t.r+t.height/2) ∧
    ColAt M S c (fun r => t.r+t.height ≤ r+t.height/2 ∧ r < t.r+t.height)
  rowFill : ∀ r < T.nr, Band F.last (F.rb r) →
    RowAt M S r (fun c => F.cb c = 2) ∧ RowAt M S r (fun c => F.cb c = 2*F.last)
  colFill : ∀ c < T.nc, Band F.last (F.cb c) →
    ColAt M S c (fun r => F.rb r = 2) ∧ ColAt M S c (fun r => F.rb r = 2*F.last)
  endFill : ∀ t ∈ T.diag, T.id t = 1 ∨ T.id t = F.last →
    ∀ c, t.onCol c → ColAt M S c (fun r => Band F.last (F.rb r))
  off : ∀ t ∈ T.diag, ∀ u ∈ T.diag, T.id t = F.peak → T.id u = F.peak →
    t.r+t.height = u.r →
    (∀ c, t.onCol c → ColAt M S c u.onRow) ∧ (∀ c, u.onCol c → ColAt M S c t.onRow)

variable {T : Tiles F} {S : Positions (top M)} (H : Hits T S)
include H

theorem Hits.row_hits {r} (hr : r < T.nr) :
    ∃ i ∈ S, row M i = r := by
  rcases T.rows r hr with h|⟨t,ht,a⟩
  · obtain ⟨i,hi,e,_⟩ := (H.rowFill r hr h).1
    exact ⟨i,hi,e⟩
  obtain ⟨i,hi,e,_⟩ := (H.rowStrip _ ht _ a).1
  exact ⟨i,hi,e⟩

theorem Hits.col_hits {c} (hc : c < T.nc) :
    ∃ i ∈ S, col M i = c := by
  rcases T.cols c hc with h|⟨t,ht,a⟩
  · obtain ⟨i,hi,e,_⟩ := (H.colFill c hc h).1
    exact ⟨i,hi,e⟩
  obtain ⟨i,hi,e,_⟩ := (H.colStrip _ ht _ a).1
  exact ⟨i,hi,e⟩

theorem Hits.first_col {t} (ht : t ∈ T.diag) {r} (hr : t.onRow r) :
    RowAt M S r (fun c => F.cb c = 2*T.id t) := by
  have h := (H.rowStrip _ ht _ hr).1
  obtain ⟨i,hi,e,a,b⟩ := h
  have := T.wide _ ht
  exact ⟨i,hi,e,T.colCode _ ht _ ⟨a,by omega⟩⟩

theorem Hits.last_row {t} (ht : t ∈ T.diag) {c} (hc : t.onCol c) :
    ColAt M S c (fun r => F.rb r = 2*T.id t) := by
  obtain ⟨i,hi,e,a,b⟩ := (H.colStrip _ ht _ hc).2
  exact ⟨i,hi,e,T.rowCode _ ht _ ⟨by omega,b⟩⟩

end
end Patterns.Array
