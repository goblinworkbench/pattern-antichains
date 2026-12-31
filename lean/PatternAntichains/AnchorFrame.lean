import PatternAntichains.CoreCapacity
import PatternAntichains.Localization

/-! Anchor block numbers are even, band numbers are odd. The same
diagonal column 4i works in row i of a full anchor or a diagonal tile
of the sparse anchor. Coordinates here are zero-based. -/
namespace Patterns.Array
open Finset Marked
open scoped Classical
noncomputable section

def Band (last x : ℕ) := ∃ s : ℕ, 2 ≤ s ∧ s+2 ≤ last ∧ x = 2*s+1
def Diagonal (last x y : ℕ) := ∃ b ∈ Icc 1 last, x = 2*b ∧ y = 2*b
def EndFill (last b x y : ℕ) :=
  (x = 2*b ∧ Band last y) ∨ (y = 2*b ∧ Band last x)
def Zones (last peak x y : ℕ) :=
  Diagonal last x y ∨ EndFill last 1 x y ∨ EndFill last last x y ∨
    (Band last x ∧ Band last y ∧ x < 2*peak ∧ 2*peak < y)

theorem Zones.interior {last peak x y : ℕ} (h : Zones last peak x y)
    {b : ℕ} (lo : 2 ≤ b) (hi : b < last) : x = 2*b ↔ y = 2*b := by
  simp only [Zones,Diagonal,EndFill,Band,mem_Icc] at h
  grind

/-- A frame specifies just the coordinate partition, permitted zones
and the diagonal marks. Capacities and chain rigidity are derived later. -/
structure Frame (M : Finset Cell) where
  last : ℕ
  peak : ℕ
  early : 2 < peak
  late : peak+1 < last
  rb : ℕ → ℕ
  cb : ℕ → ℕ
  rmono : Monotone rb
  cmono : Monotone cb
  start : ℕ → ℕ
  first : ℕ → ℕ
  size : ℕ → ℕ
  pos : ∀ b ∈ Icc 1 last, 0 < size b
  level : ∀ b ∈ Icc 1 last, ∀ r, rb r = 2*b ↔ r ∈ Ico (start b) (start b+size b)
  strip : ∀ b ∈ Icc 1 last, ∀ i < size b, cb (first b + 4*i) = 2*b
  guide : ∀ b ∈ Icc 1 last, ∀ i < size b, (start b+i, first b+4*i) ∈ M
  zones : ∀ z ∈ M, Zones last peak (rb z.1) (cb z.2)

variable {M : Finset Cell} (F : Frame M)

def Frame.X (i) := F.rb (row M i)
def Frame.Y (i) := F.cb (col M i)
def Frame.block (r : ℕ) := F.rb r / 2
def Frame.span (b) := Ico (F.start b) (F.start b+F.size b)
def Frame.anchors : Positions (top M) :=
  univ.filter fun i => Diagonal F.last (F.X i) (F.Y i)
def Frame.fill : Positions (top M) :=
  univ.filter fun i => EndFill F.last 1 (F.X i) (F.Y i) ∨
    EndFill F.last F.last (F.X i) (F.Y i)

theorem Frame.span_card (b) : (F.span b).card = F.size b := by simp [Frame.span]

theorem Frame.mem_anchor (i) :
    i ∈ F.anchors ↔ Diagonal F.last (F.X i) (F.Y i) := by simp [Frame.anchors]

theorem Frame.anchor_level {i} (hi : i ∈ F.anchors) :
    F.block (row M i) ∈ Icc 1 F.last ∧
    F.X i = 2*F.block (row M i) ∧ F.Y i = 2*F.block (row M i) := by
  obtain ⟨b,hb,p,q⟩ := (F.mem_anchor i).mp hi
  have e : F.block (row M i) = b := by
    change F.X i / 2 = b
    omega
  rwa [e, and_iff_right hb,and_iff_right p]

theorem Frame.level_at {b r} (hb : b ∈ Icc 1 F.last) (hr : r ∈ F.span b) :
    F.rb r = 2*b ∧ F.block r = b := by
  have h := (F.level b hb r).mpr hr
  exact ⟨h,by unfold Frame.block; omega⟩

def Frame.diag (r : ℕ) := F.first (F.block r) + 4*(r-F.start (F.block r))

theorem Frame.diag_info {b r} (hb : b ∈ Icc 1 F.last) (hr : r ∈ F.span b) :
    F.cb (F.diag r) = 2*b ∧ (r,F.diag r) ∈ M := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  have h : r-F.start b < F.size b := by omega
  rw [Frame.diag,(F.level_at hb hr).2]
  exact ⟨F.strip b hb _ h,by simpa only [Nat.add_sub_of_le lo] using F.guide b hb _ h⟩

theorem Frame.diag_mark {b r} (hb : b ∈ Icc 1 F.last) (hr : r ∈ F.span b) :
    ∃ i ∈ F.anchors, row M i = r ∧ col M i = F.diag r := by
  obtain ⟨a,m⟩ := F.diag_info hb hr
  obtain ⟨i,e⟩ := (cell_range M _).mpr m
  refine ⟨i,(F.mem_anchor i).mpr ⟨b,hb,?_,?_⟩,congrArg Prod.fst e,congrArg Prod.snd e⟩
  · simpa only [Frame.X,row,e] using (show F.rb (cell M i).1 = 2*b by
      rw [e]; exact (F.level_at hb hr).1)
  · unfold Frame.Y col
    rw [e]
    exact a

theorem Frame.span_subset {b} (hb : b ∈ Icc 1 F.last) : F.span b ⊆ F.anchors.image (row M) := by
  intro r hr
  obtain ⟨i,hi,e,_⟩ := F.diag_mark hb hr
  exact mem_image.mpr ⟨i,hi,e⟩

theorem Frame.locate {r} (hr : r ∈ F.anchors.image (row M)) :
    F.block r ∈ Icc 1 F.last ∧ r ∈ F.span (F.block r) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨b,e,_⟩ := F.anchor_level hi
  exact ⟨b,(F.level _ b _).mp e⟩

theorem Frame.diag_order {r s} (hr : r ∈ F.anchors.image (row M))
    (hs : s ∈ F.anchors.image (row M)) (le : r ≤ s) : F.diag r ≤ F.diag s := by
  obtain ⟨a,b⟩ := F.locate hr
  obtain ⟨c,d⟩ := F.locate hs
  have ord : F.block r ≤ F.block s := Nat.div_le_div_right (F.rmono le)
  rcases ord.eq_or_lt with h|h
  · rw [Frame.diag,Frame.diag,h]
    omega
  apply le_of_lt
  apply F.cmono.reflect_lt
  rw [(F.diag_info a b).1,(F.diag_info c d).1]
  exact Nat.mul_lt_mul_of_pos_left h (by decide)

/-- Extend the actual diagonal choices across gaps in the anchor rows. -/
def Frame.track (r : ℕ) :=
  ((F.anchors.image (row M)).filter (· ≤ r)).sup F.diag

theorem Frame.track_mono : Monotone F.track := by
  intro r s le
  unfold Frame.track
  apply Finset.sup_mono
  intro x h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans le⟩

theorem Frame.track_mark {r} (hr : r ∈ F.anchors.image (row M)) :
    ∃ i ∈ F.anchors, row M i = r ∧ col M i = F.track r := by
  have eq : F.track r = F.diag r := by
    unfold Frame.track
    apply le_antisymm
    · exact Finset.sup_le fun _ m => F.diag_order (mem_filter.mp m).1 hr (mem_filter.mp m).2
    · exact Finset.le_sup (f := F.diag) (mem_filter.mpr ⟨hr,le_rfl⟩)
  rw [eq]
  exact F.diag_mark (F.locate hr).1 (F.locate hr).2

end
end Patterns.Array
