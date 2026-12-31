import PatternAntichains.Ruler

/-! Parameters of a concrete grid. Pad unused band space with dummy
rows and columns. Give each anchor row a private interval of L columns
in its tile. The extra thin guide at slope four retains Frame's track. -/
namespace Patterns.Array
open Finset Marked
open scoped Classical
noncomputable section

/-- The actual longest weakly ordered edge set, computed before allocating
the sparse anchor. -/
def longest (E : Finset (ℕ × ℕ)) :=
  (E.powerset.filter fun S => ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → a.2 ≤ b.2).sup card

theorem longest_cap (E) : ChainCap E (longest E) :=
  fun _ h k => le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h,k⟩)

theorem longest_le {E k} (h : ChainCap E k) : longest E ≤ k :=
  Finset.sup_le fun _ m => h _ (mem_powerset.mp (mem_filter.mp m).1) (mem_filter.mp m).2

/-- Gates occupy the initial l left indices. G has ordinary edges only.
Pool tests below use zero-based natural labels. -/
structure Blueprint (m n l : ℕ) where
  D : ℕ
  L : ℕ
  big : 20 ≤ D
  wide : 4 ≤ L
  bits : l ≤ m
  hub : Fin n
  G : Finset (Fin m × Fin n)
  ord : ∀ e ∈ G, l ≤ e.1.val
  neighbor : ∀ i : Fin m, l ≤ i.val → ∃ j, (i,j) ∈ G
  left : Fin m → Finset ℕ
  right : Fin n → Finset ℕ
  leftSome : ∀ i : Fin m, l ≤ i.val → ∃ a < D, a ∈ left i
  rightSome : ∀ j, ∃ b < D, b ∈ right j
  fullHub : ∀ b < D, b ∈ right hub
  need : ℕ → Word l
  free : ∃ b < D, need b = ∅

variable {m n l : ℕ} (B : Blueprint m n l)

def Blueprint.edges := B.G.image fun e => (e.1.val,e.2.val)
def Blueprint.limit := longest B.edges
def Blueprint.cost := 6*B.L + 4*B.D + B.limit*B.D + 2*l
def Blueprint.layers := B.cost / B.L + 1
def Blueprint.last (_ : Blueprint m n l) := 2*(m+n)+4
def Blueprint.peak (_ : Blueprint m n l) := 2+m+n
def Blueprint.groups := 4*B.L + 2*(B.D/B.L+1)
def Blueprint.R := B.groups*B.L
def Blueprint.W := B.D*(2*B.L+l*B.L+1)
def Blueprint.Ω := (B.last-3)*B.R
def Blueprint.End (b : ℕ) := b = 1 ∨ b = B.last
def Blueprint.u (b : ℕ) := if b = 2 ∨ b = B.last-1 then 8*B.L else B.L
def Blueprint.count (b : ℕ) := if b = B.peak then B.layers else 1
def Blueprint.v (b : ℕ) := if B.End b then B.Ω else B.u b * B.L
def Blueprint.height (b : ℕ) := B.count b * B.u b
def Blueprint.width (b : ℕ) := B.count b * B.v b
def Blueprint.axis (f : ℕ → ℕ) (w : ℕ) : Ruler :=
  ⟨2*B.last+1,fun i => if i < 2 then 0 else if i%2 = 0 then f (i/2)
    else if Band B.last i then w else 0⟩
def Blueprint.X := B.axis B.height B.R
def Blueprint.Y := B.axis B.width B.W
def Blueprint.r (b : ℕ) := B.X.start (2*b)
def Blueprint.c (b : ℕ) := B.Y.start (2*b)
def Blueprint.x (s : ℕ) := B.X.start (2*s+1)
def Blueprint.y (s : ℕ) := B.Y.start (2*s+1)

theorem Blueprint.pos : 0 < B.L := by have := B.wide; omega
theorem Blueprint.early : 2 < B.peak := by have := B.hub.isLt; unfold peak; omega
theorem Blueprint.late : B.peak+1 < B.last := by unfold peak last; omega

theorem Blueprint.room : 2*B.D ≤ B.R ∧ B.L * B.L ≤ B.R := by
  have h := (Nat.div_lt_iff_lt_mul B.pos).mp (Nat.lt_succ_self (B.D/B.L))
  change B.D < (B.D/B.L+1)*B.L at h
  unfold R groups
  rw [add_mul,mul_assoc,mul_assoc]
  omega

theorem Blueprint.row_room : 2*B.D ≤ B.R := B.room.1

theorem Blueprint.wide_end : B.L * B.L ≤ B.Ω := by
  have := B.early
  have := B.late
  exact B.room.2.trans (Nat.le_mul_of_pos_left B.R (by omega))

theorem Blueprint.row_size (b) : B.L ≤ B.u b ∧ B.u b ≤ 8*B.L := by
  unfold u
  split <;> omega

theorem Blueprint.col_size (b) : B.u b * B.L ≤ B.v b := by
  unfold v
  split
  · rename_i e
    have := B.early
    have := B.late
    unfold End at e
    rw [u,if_neg (by omega)]
    exact B.wide_end
  exact le_rfl

theorem Blueprint.up (b) : 0 < B.u b := B.pos.trans_le (B.row_size b).1
theorem Blueprint.vp (b) : 0 < B.v b := (Nat.mul_pos (B.up b) B.pos).trans_le (B.col_size b)
theorem Blueprint.four (b) : 4 * B.u b ≤ B.v b := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ B.wide).trans (B.col_size b)

theorem Blueprint.cp (b) : 0 < B.count b := by unfold count layers; split <;> exact Nat.succ_pos _

theorem Blueprint.size_end {b} (e : B.End b) :
    B.count b = 1 ∧ B.u b = B.L ∧ B.v b = B.Ω := by
  have := B.early
  have := B.late
  rw [v,if_pos e]
  unfold End at e
  rw [count,if_neg (by omega),u,if_neg (by omega)]
  exact ⟨rfl,rfl,rfl⟩

theorem Blueprint.tall : B.cost < B.height B.peak := by
  have := B.early
  have := B.late
  rw [height,count,if_pos rfl,u,if_neg (by omega)]
  exact (Nat.div_lt_iff_lt_mul B.pos).mp (Nat.lt_succ_self _)

theorem Blueprint.even {b} (h : b ∈ Icc 1 B.last) (f w) :
    (B.axis f w).len (2*b) = f b := by
  rw [mem_Icc] at h
  change (if _ then _ else if _ then _ else _) = _
  rw [if_neg (by omega),if_pos (by omega),show 2*b/2=b by omega]

theorem Blueprint.odd {s} (a : 2 ≤ s) (b : s+2 ≤ B.last) (f w) :
    (B.axis f w).len (2*s+1) = w := by
  change (if _ then _ else if _ then _ else _) = _
  rw [if_neg (by omega),if_neg (by omega),if_pos (show Band B.last _ from ⟨s,a,b,rfl⟩)]

theorem Blueprint.even_iff {b} (h : b ∈ Icc 1 B.last) (f w t) :
    (B.axis f w).code t = 2*b ↔ (B.axis f w).start (2*b) ≤ t ∧
      t < (B.axis f w).start (2*b) + f b := by
  have := mem_Icc.mp h
  rw [(B.axis f w).bounds (i := 2*b) (by change _ < 2*B.last+1; omega),B.even h]

theorem Blueprint.odd_iff {s} (a : 2 ≤ s) (b : s+2 ≤ B.last) (f w t) :
    (B.axis f w).code t = 2*s+1 ↔ (B.axis f w).start (2*s+1) ≤ t ∧
      t < (B.axis f w).start (2*s+1) + w := by
  rw [(B.axis f w).bounds (i := 2*s+1) (by change _ < 2*B.last+1; omega),B.odd a b]

theorem Blueprint.axis_cases {f w t} (h : t < (B.axis f w).total) :
    Band B.last ((B.axis f w).code t) ∨
      ∃ b ∈ Icc 1 B.last, (B.axis f w).code t = 2*b := by
  obtain ⟨u,a,b⟩ := (B.axis f w).locate h
  generalize (B.axis f w).code t = i at *
  have e : (B.axis f w).len i ≠ 0 := by omega
  change i < 2*B.last+1 at u
  simp only [axis] at e
  split_ifs at e with l r z
  · contradiction
  · exact .inr ⟨i/2,mem_Icc.mpr (by omega),by omega⟩
  · exact .inl z
  contradiction

theorem Blueprint.rlevel {b} (h : b ∈ Icc 1 B.last) (t) :
    B.X.code t = 2*b ↔ B.r b ≤ t ∧ t < B.r b + B.height b :=
  B.even_iff h _ _ _

theorem Blueprint.clevel {b} (h : b ∈ Icc 1 B.last) (t) :
    B.Y.code t = 2*b ↔ B.c b ≤ t ∧ t < B.c b + B.width b :=
  B.even_iff h _ _ _

theorem Blueprint.xlevel {s} (a : 2 ≤ s) (b : s+2 ≤ B.last) (t) :
    B.X.code t = 2*s+1 ↔ B.x s ≤ t ∧ t < B.x s + B.R :=
  B.odd_iff a b _ _ _

theorem Blueprint.ylevel {s} (a : 2 ≤ s) (b : s+2 ≤ B.last) (t) :
    B.Y.code t = 2*s+1 ↔ B.y s ≤ t ∧ t < B.y s + B.W :=
  B.odd_iff a b _ _ _

end
end Patterns.Array
