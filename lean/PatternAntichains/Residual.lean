import PatternAntichains.SharedGraph
import PatternAntichains.GridTotal

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- Upper estimates that depend only on the dimensions. An O(D²) bound
on the sparse height is unnecessary for the residual-length inequality.
The worst possible graph is allowed in these estimates. -/
def reserveCost (m n l D L : ℕ) :=
  let b := 2*(m+n)+4
  let a := 7*L + 4*D + (m+n)*D + 2*l
  let o := (b-3)*(4*L*L + 2*(D+L))
  let w := D*(2*L+l*L+1)
  let cols := (2*b+1)*(w + 8*L*L) + L*a + o + o
  let anchors := b*(8*L*(1+3*(8*L*L))) + a*(1+3*(8*L*L)) +
    L*(1+3*o) + L*(1+3*o)
  anchors + (L*cols + o*L + (L*cols + o*L)) +
    (m*(D*(2*(2*L))) + n*(D*(2*(2*L+1)))) + l*(D*(4*L))

theorem three_extras (s : Finset ℕ) (v : ℕ → ℕ) (a b c x y z k : ℕ)
    (h : ∀ i ∈ s, v i ≤ k + (if i = a then x else 0) +
      (if i = b then y else 0) + (if i = c then z else 0)) :
    ∑ i ∈ s, v i ≤ s.card*k+x+y+z := by
  have u (i j : ℕ) : (∑ r ∈ s, if r = i then j else 0) ≤ j := by
    rw [sum_ite_eq']
    split <;> omega
  have m := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at m
  exact m.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (u a x) _) (u b y)) (u c z))

def Blueprint.ceilHeight := 7*B.L + 4*B.D + (m+n)*B.D + 2*l
def Blueprint.ceilEnd := (B.last-3)*(4*B.L*B.L + 2*(B.D+B.L))
def Blueprint.ceilCols := (2*B.last+1)*(B.W+8*B.L*B.L) + B.L*B.ceilHeight + B.ceilEnd+B.ceilEnd
def Blueprint.ceilBulk :=
  B.last*(8*B.L*(1+3*(8*B.L*B.L))) + B.ceilHeight*(1+3*(8*B.L*B.L)) +
    B.L*(1+3*B.ceilEnd) + B.L*(1+3*B.ceilEnd)

theorem Blueprint.end_bound : B.Ω ≤ B.ceilEnd := by
  apply Nat.mul_le_mul_left
  unfold R groups
  have h := Nat.div_mul_le_self B.D B.L
  rw [add_mul,mul_assoc 2,add_mul,one_mul]
  omega

theorem Blueprint.peak_bound : B.height B.peak ≤ B.ceilHeight := by
  have := B.early
  have := B.late
  rw [height,count,if_pos rfl,u,if_neg (by omega),layers,Nat.succ_mul]
  have h := Nat.div_mul_le_self B.cost B.L
  have k := Nat.mul_le_mul_right B.D B.limit_le
  unfold ceilHeight
  unfold cost at *
  omega

theorem Blueprint.column_bound : B.Y.total ≤ B.ceilCols := by
  have point (i) (_ : i ∈ range B.Y.stop) :
      B.Y.len i ≤ (B.W+8*B.L*B.L) + (if i = 2*B.peak then B.L*B.ceilHeight else 0) +
        (if i = 2 then B.ceilEnd else 0) + (if i = 2*B.last then B.ceilEnd else 0) := by
    change (if i < 2 then 0 else if i%2=0 then B.width (i/2)
      else if Band B.last i then B.W else 0) ≤ _
    split
    · omega
    split
    · rename_i even
      by_cases endb : B.End (i/2)
      · rw [(B.end_dim endb).2]
        have := B.end_bound
        unfold End at endb
        split_ifs <;> omega
      rw [width,v,if_neg endb,← mul_assoc,← height]
      by_cases p : i/2 = B.peak
      · rw [p,if_pos (show i = 2*B.peak by omega),mul_comm B.L]
        have := Nat.mul_le_mul_right B.L B.peak_bound
        omega
      rw [height,count,if_neg p,one_mul]
      have := Nat.mul_le_mul_right B.L (B.row_size (i/2)).2
      omega
    split <;> omega
  have t := three_extras _ _ _ _ _ _ _ _ _ point
  rw [card_range] at t
  exact t

theorem Blueprint.bulk_bound : (∑ b ∈ Icc 1 B.last, B.bulk b) ≤ B.ceilBulk := by
  have h (b) (_ : b ∈ Icc 1 B.last) :
      B.bulk b ≤ 8*B.L*(1+3*(8*B.L*B.L)) +
        (if b = B.peak then B.ceilHeight*(1+3*(8*B.L*B.L)) else 0) +
        (if b = 1 then B.L*(1+3*B.ceilEnd) else 0) +
        (if b = B.last then B.L*(1+3*B.ceilEnd) else 0) := by
    rw [show B.bulk b = B.height b*(1+3*B.v b) by unfold bulk height; ring]
    by_cases e : B.End b
    · rw [(B.end_dim e).1,(B.size_end e).2.2]
      have := Nat.mul_le_mul_left B.L (show 1+3*B.Ω ≤ 1+3*B.ceilEnd by
        have := B.end_bound; omega)
      unfold End at e
      split_ifs <;> omega
    have g : 1+3*B.v b ≤ 1+3*(8*B.L*B.L) := by
      rw [v,if_neg e]
      have := Nat.mul_le_mul_right B.L (B.row_size b).2
      omega
    by_cases p : b = B.peak
    · rw [if_pos p,p]
      have := Nat.mul_le_mul B.peak_bound g
      rw [p] at this
      omega
    have a : B.height b ≤ 8*B.L := by
      rw [height,count,if_neg p,one_mul]
      exact (B.row_size _).2
    have := Nat.mul_le_mul a g
    omega
  have t := three_extras _ _ _ _ _ _ _ _ _ h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at t
  exact t

theorem Blueprint.overhead_le : B.overhead ≤ reserveCost m n l B.D B.L := by
  have a := B.bulk_bound
  have k := Nat.mul_le_mul_left B.L B.column_bound
  have u := Nat.mul_le_mul_right B.L B.end_bound
  have e : (B.last-3)*(B.groups*(B.L*B.L)) = B.Ω * B.L := by unfold Ω R; ring
  rw [overhead,e]
  change _ ≤ B.ceilBulk + (B.L*B.ceilCols + B.ceilEnd*B.L +
    (B.L*B.ceilCols + B.ceilEnd*B.L)) + _ + _
  omega

end
end Patterns.Array
