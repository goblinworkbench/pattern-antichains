import PatternAntichains.PhysicalReading

/-! The singleton high tie and three long ties in a gate. The two core
hits may use different compatible hub labels. -/
namespace Patterns.Array
open Finset Marked Encoding AnchorData
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n : ℕ} {E : Finset (Fin m × Fin n)}
variable {P : Pieces F} {B : Plan P E}

/-- The high tie of label one is marked in just one of its columns. -/
structure Switch (B : Plan P E) (i : Fin m) where
  bit : Fin (top M).len
  atTie : B.layout.left i bit
  one : B.minus i 1 bit
  binary : ∀ p, B.layout.left i p → B.layout.name i p < 2
  single : ∀ p, B.layout.left i p → B.minus i 1 p → col M p = col M bit

variable (H : Cells B) {i : Fin m} (K : Switch B i)
include H

theorem Cells.polarity {p a} (hp : B.layout.left i p)
    (h : row M p = B.lr i + 2*a) : B.minus i a p := by
  have t := H.left_at hp
  rw [B.name (Or.inl h)] at t
  exact t.resolve_right (fun k => by have := k.1; omega)

theorem Cells.reverse_polarity {p a} (hp : B.layout.left i p)
    (h : row M p = B.lr i + 2*a+1) : B.plus i a p := by
  have t := H.left_at hp
  rw [B.name (Or.inr h)] at t
  exact t.resolve_left (fun k => by have := k.1; omega)

def Cells.gate (H : Cells B) (K : Switch B i) : Gate P.bands where
  s := B.layout.ls i
  u := B.layout.lu i
  first := (B.layout.leftGap i).1
  sep := (B.layout.leftGap i).2.1
  last := (B.layout.leftGap i).2.2
  base := B.lr i
  bit := K.bit
  bitPos := K.atTie.1
  bitVal := K.atTie.2
  bitRow := K.one.1
  unique p h k e := by
    have hp : B.layout.left i p := ⟨h,k⟩
    have a : B.minus i 1 p := H.polarity hp e
    apply cell_injective M
    exact Prod.ext (a.1.trans K.one.1.symm) (K.single p hp a)
  bounds p h k := by
    have hp : B.layout.left i p := ⟨h,k⟩
    have l := K.binary p hp
    change B.lr i ≤ row M p ∧ row M p < B.lr i + 4
    rcases H.left_at hp with a|a <;> have := a.1 <;> omega
  labels p q h k h' k' l := H.geometry.leftOrder i p q ⟨h,k⟩ ⟨h',k'⟩ l
  fall p q a h k h' k' u v := by
    have x := H.polarity (i := i) (a := a) (p := p) ⟨h,k⟩ u
    have y := H.reverse_polarity (i := i) (a := a) (p := q) ⟨h',k'⟩ v
    exact (val_lt M _ _).mpr (.inl (y.2.2.trans_le x.2.1))

theorem Cells.cover_gate {S : Positions (top M)}
    (high : ∃ p ∈ S, B.layout.left i p ∧ B.minus i 0 p)
    (low : ∀ a < 2, ∃ p ∈ S, B.layout.left i p ∧ B.plus i a p)
    (core : ∀ a < 2, ∃ j b, (B.table S).site i j a b) :
    (H.gate K).Covered S := by
  constructor
  · obtain ⟨p,hp,t,h⟩ := high
    exact ⟨p,hp,t,by simpa using h.1⟩
  · intro a ha
    obtain ⟨p,hp,t,h⟩ := low a ha
    exact ⟨p,hp,t,h.1⟩
  intro a ha
  obtain ⟨j,b,p,hp,t,h⟩ := core a ha
  refine ⟨p,hp,?_,h.1⟩
  change 2*B.layout.lu i + 1 < P.bands.val p
  rw [t.2]
  have := B.layout.colSep i j
  omega

end
end Patterns.Array
