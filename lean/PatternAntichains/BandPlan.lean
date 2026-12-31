import PatternAntichains.ArrayRigidity
import PatternAntichains.Occurrence
import PatternAntichains.GateWords

/-! The numbered gaps and local coordinates of §8. Left vertices are
numbered with the gates first. An ordinary right label has zero chunks,
a hub label has one chunk per gate followed by the ordinary column. -/
namespace Patterns.Array
open Finset Marked Encoding
noncomputable section

variable {M : Finset Cell} {F : Frame M} {m n : ℕ}

structure Plan (P : Pieces F) (E : Finset (Fin m × Fin n)) where
  count : F.last = 2*(m+n)+4
  neighbor : ∀ i, ∃ j, (i,j) ∈ E
  lr : Fin m → ℕ
  lc : Fin m → ℕ
  rr : Fin n → ℕ
  rc : Fin n → ℕ
  chunks : Fin n → ℕ

variable {P : Pieces F} {E : Finset (Fin m × Fin n)} (B : Plan P E)

def Plan.width (j : Fin n) := 2*P.L + B.chunks j*P.L + 1
def Plan.leftStart (i : Fin m) (a : ℕ) := B.lc i + a*(2*P.L)
def Plan.rightStart (j : Fin n) (b : ℕ) := B.rc j + b*B.width j
def Plan.rightRow (j : Fin n) (b : ℕ) := B.rr j + 2*(P.D-1-b)
def Plan.center (j : Fin n) (b : ℕ) := B.rightStart j b + P.L
def Plan.single (j : Fin n) (b : ℕ) := B.center j b + B.chunks j*P.L

def Plan.layout : Layout P.bands E where
  ls i := 2+i.val
  rs j := 2+m+(n-1-j.val)
  lu i := 3+m+n+(m-1-i.val)
  ru j := 3+2*m+n+j.val
  base := B.lr
  label j p := (col M p - B.rc j) / B.width j
  leftGap i := by change _ ∧ _ ∧ _ ≤ F.last; rw [B.count]; omega
  rightGap j := by change _ ∧ _ ∧ _ ≤ F.last; rw [B.count]; omega
  rowSep i j := by omega
  colSep i j := by omega
  lsInj := fun _ _ h => Fin.ext (by dsimp only at h; omega)
  luInj := fun _ _ h => Fin.ext (by dsimp only at h; omega)
  rsInj := fun _ _ h => Fin.ext (by dsimp only at h; omega)
  ruInj := fun _ _ h => Fin.ext (by dsimp only at h; omega)
  neighbor := B.neighbor

def Plan.minus (i : Fin m) (a : ℕ) (p : Fin (top M).len) :=
  row M p = B.lr i + 2*a ∧ B.leftStart i a + P.L ≤ col M p ∧
    col M p < B.leftStart i a + 2*P.L

def Plan.plus (i : Fin m) (a : ℕ) (p : Fin (top M).len) :=
  row M p = B.lr i + 2*a + 1 ∧ B.leftStart i a ≤ col M p ∧
    col M p < B.leftStart i a + P.L

def Plan.low (j : Fin n) (b : ℕ) (p : Fin (top M).len) :=
  row M p = B.rightRow j b ∧ B.rightStart j b ≤ col M p ∧ col M p < B.center j b

def Plan.high (j : Fin n) (b : ℕ) (p : Fin (top M).len) :=
  row M p = B.rightRow j b + 1 ∧ B.single j b < col M p ∧
    col M p ≤ B.single j b + P.L

def Plan.siteCol (i : Fin m) (j : Fin n) (b : ℕ) (p : Fin (top M).len) :=
  if i.val < B.chunks j then
    B.center j b + i.val*P.L ≤ col M p ∧ col M p < B.center j b + (i.val+1)*P.L
  else col M p = B.single j b

def Plan.site (i : Fin m) (j : Fin n) (a b : ℕ) (p : Fin (top M).len) :=
  row M p = B.lr i + 2*a + 1 ∧ B.siteCol i j b p

/-- Restrictions on individual marked cells only. The order and pairing
constraints of Encoding.Geometry are consequences. -/
structure Cells (B : Plan P E) : Prop where
  left : ∀ i p, B.layout.left i p → ∃ a, B.minus i a p ∨ B.plus i a p
  right : ∀ j p, B.layout.right j p → ∃ b < P.D, B.low j b p ∨ B.high j b p
  core : ∀ i j p, B.layout.core i j p → ∃ a b, B.site i j a b p

theorem Plan.name {i a p} (h : row M p = B.lr i + 2*a ∨ row M p = B.lr i + 2*a+1) :
    B.layout.name i p = a := by
  change (row M p - B.lr i)/2 = a
  omega

theorem Plan.label {j b p} (h : B.rightStart j b ≤ col M p)
    (k : col M p ≤ B.single j b + P.L) : B.layout.label j p = b := by
  apply Nat.div_eq_of_lt_le
  · unfold Plan.rightStart at h
    omega
  · unfold Plan.single Plan.center Plan.rightStart at k
    rw [Nat.add_mul,one_mul]
    unfold Plan.width at k ⊢
    omega

theorem Plan.site_range {i j b p} (h : B.siteCol i j b p) :
    B.center j b ≤ col M p ∧ col M p ≤ B.single j b := by
  unfold Plan.siteCol at h
  unfold Plan.single
  split at h
  · rename_i hi
    have := Nat.mul_le_mul_right P.L (show i.val+1 ≤ B.chunks j from hi)
    omega
  · unfold Plan.single at h
    omega

theorem Plan.site_order {i k j b p q} (h : B.siteCol i j b p) (u : B.siteCol k j b q)
    (l : i.val < k.val) : col M p ≤ col M q := by
  have a := (B.site_range h).2
  unfold Plan.siteCol at h u
  by_cases f : k.val < B.chunks j
  · rw [if_pos f] at u
    rw [if_pos (l.trans f)] at h
    have := Nat.mul_le_mul_right P.L (show i.val + 1 ≤ k.val from l)
    omega
  rw [if_neg f] at u
  exact a.trans_eq u.symm

end
end Patterns.Array
