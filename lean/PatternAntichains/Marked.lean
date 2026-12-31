import PatternAntichains.Decode
import PatternAntichains.Anchors
import Mathlib.Data.Prod.Lex

/-! The two readings of a finite marked array (§8). Coordinates start at zero.
There is no rectangularity or coverage assumption in the permutation construction. -/
namespace Patterns.Marked
open Finset
noncomputable section

variable (M : Finset Cell)

def posKey (z : Cell) : ℕ ×ₗ ℕᵒᵈ := toLex (z.1, OrderDual.toDual z.2)
def valKey (z : Cell) : ℕ ×ₗ ℕ := toLex (z.2, z.1)

theorem pos_inj : Function.Injective posKey := by
  intro a b h
  have e := toLex.injective h
  exact Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem val_inj : Function.Injective valKey := by
  intro a b h
  have e := toLex.injective h
  exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

variable {α : Type} [LinearOrder α]

def rank (k : Cell → α) (hk : Function.Injective k) : M ≃ Fin M.card :=
  let e : M ≃ (M.image k : Finset α) := Equiv.ofBijective
    (fun z => ⟨k z, mem_image_of_mem k z.property⟩) (by
      constructor
      · exact fun _ _ h => Subtype.ext (hk (congrArg Subtype.val h))
      · rintro ⟨y, hy⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        exact ⟨⟨z, hz⟩, rfl⟩)
  e.trans ((M.image k).orderIsoOfFin (card_image_of_injective _ hk)).symm.toEquiv

theorem rank_lt (k : Cell → α) (hk : Function.Injective k) (x y : M) :
    rank M k hk x < rank M k hk y ↔ k x < k y :=
  ((M.image k).orderIsoOfFin (card_image_of_injective _ hk)).symm.lt_iff_lt

/-- Rows increase, columns decrease on ties. In value order both increase,
with columns primary. Every mark occurs once. -/
def top : Pattern :=
  ⟨M.card, (rank M posKey pos_inj).symm.trans (rank M valKey val_inj)⟩

def cell (i : Fin (top M).len) : Cell := (rank M posKey pos_inj).symm i
def row (i : Fin (top M).len) := (cell M i).1
def col (i : Fin (top M).len) := (cell M i).2

theorem marked (i) : cell M i ∈ M := ((rank M posKey pos_inj).symm i).property

theorem cell_injective : Function.Injective (cell M) :=
  fun _ _ h => (rank M posKey pos_inj).symm.injective (Subtype.ext h)

theorem cell_range (z) : (∃ i, cell M i = z) ↔ z ∈ M := by
  constructor
  · rintro ⟨i, rfl⟩
    exact marked M i
  · intro h
    exact ⟨rank M posKey pos_inj ⟨z,h⟩,
      congrArg Subtype.val ((rank M posKey pos_inj).symm_apply_apply ⟨z,h⟩)⟩

theorem pos_lt (i j) :
    i < j ↔ row M i < row M j ∨ row M i = row M j ∧ col M j < col M i := by
  let r := rank M posKey pos_inj
  have h := rank_lt M posKey pos_inj (r.symm i) (r.symm j)
  change r (r.symm i) < r (r.symm j) ↔ _ at h
  rw [r.apply_symm_apply, r.apply_symm_apply, Prod.Lex.lt_iff] at h
  exact h

theorem val_lt (i j) :
    (top M).perm i < (top M).perm j ↔
      col M i < col M j ∨ col M i = col M j ∧ row M i < row M j := by
  exact (rank_lt M valKey val_inj ((rank M posKey pos_inj).symm i)
    ((rank M posKey pos_inj).symm j)).trans Prod.Lex.lt_iff

theorem rows : Monotone (row M) := by
  intro i j h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  rcases (pos_lt M i j).mp h with h|h
  · exact h.le
  · exact h.1.le

theorem cols {i j} (h : (top M).perm i < (top M).perm j) : col M i ≤ col M j := by
  rcases (val_lt M i j).mp h with h|h
  · exact h.le
  · exact h.1.le

theorem same_row (i j) (h : i < j) (e : row M i = row M j) :
    (top M).perm j < (top M).perm i :=
  (val_lt M j i).mpr (.inl (((pos_lt M i j).mp h).resolve_left e.not_lt).2)

theorem rise (i j) (h : row M i < row M j) (e : col M i ≤ col M j) :
    (top M).perm i < (top M).perm j :=
  (val_lt M i j).mpr (e.lt_or_eq.imp_right fun he => ⟨he,h⟩)

theorem increasing_pair (i j) :
    (i < j ∧ (top M).perm i < (top M).perm j) ↔
      row M i < row M j ∧ col M i ≤ col M j := by
  constructor
  · rintro ⟨h,v⟩
    exact ⟨(rows M h.le).lt_of_ne fun e => v.not_gt (same_row M i j h e), cols M v⟩
  · rintro ⟨h,v⟩
    exact ⟨(rows M).reflect_lt h, rise M i j h v⟩

/-- Coordinate tests on marks of the selected set, before taking a pattern.
Across columns the row inequality may be an equality. -/
structure Witnesses (S : Positions (top M)) : Prop where
  rowFull : ∀ i ∈ S, ∀ k ≤ row M i, ∃ j ∈ S, row M j = k
  colFull : ∀ i ∈ S, ∀ k ≤ col M i, ∃ j ∈ S, col M j = k
  rowCross : ∀ i ∈ S, ∀ j ∈ S, row M i + 1 = row M j →
    ∃ a ∈ S, ∃ b ∈ S, row M a = row M i ∧ row M b = row M j ∧ col M a ≤ col M b
  colCross : ∀ i ∈ S, ∀ j ∈ S, col M i + 1 = col M j →
    ∃ a ∈ S, ∃ b ∈ S, col M a = col M i ∧ col M b = col M j ∧ row M b ≤ row M a

/-- Transfer witnesses to the actual boundaries of the two readings. -/
theorem grid {S : Positions (top M)} (h : Witnesses M S) : CoveredGrid (cell M) S := by
  let β := pattern (top M) S
  let f : Fin β.len → Fin (top M).len := S.orderEmbOfFin rfl
  have hf : Matches (top M) β f := matches_pattern _ _
  have into (i) : f i ∈ S := orderEmbOfFin_mem _ _ _
  have onto (x) (hx : x ∈ S) : ∃ i, f i = x := by
    change x ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact hx
  let g := f ∘ β.perm.symm
  have gin (i) : g i ∈ S := into _
  have gon (x) (hx : x ∈ S) : ∃ i, g i = x := by
    obtain ⟨i, rfl⟩ := onto x hx
    exact ⟨β.perm i, by simp [g]⟩
  have gg (i j) (hij : i < j) : (top M).perm (g i) < (top M).perm (g j) :=
    (hf.2 _ _).mp (by simpa)
  change LineCover (row M ∘ f) β.perm ∧
    LineCover (col M ∘ g) (fun i => OrderDual.toDual (β.perm.symm i))
  refine ⟨⟨(rows M).comp hf.1.monotone, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i k hk
    obtain ⟨a, ha, e⟩ := h.rowFull _ (into i) k hk
    obtain ⟨j, rfl⟩ := onto _ ha
    exact ⟨j, e⟩
  · intro i j hij he
    exact (hf.2 _ _).mpr (same_row M _ _ (hf.1 hij) he)
  · intro i j hij
    obtain ⟨a, ha, b, hb, ra, rb, v⟩ := h.rowCross _ (into i) _ (into j) hij
    obtain ⟨x, rfl⟩ := onto _ ha
    obtain ⟨y, rfl⟩ := onto _ hb
    change row M (f i) + 1 = row M (f j) at hij
    exact ⟨x,y,ra,rb,(hf.2 _ _).mpr (rise M _ _ (by omega) v)⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl|l
    · exact le_rfl
    exact cols M (gg i j l)
  · intro i k hk
    obtain ⟨a, ha, e⟩ := h.colFull _ (gin i) k hk
    obtain ⟨j, rfl⟩ := gon _ ha
    exact ⟨j, e⟩
  · intro i j hij he
    change col M (g i) = col M (g j) at he
    have r := (((val_lt M _ _).mp (gg i j hij)).resolve_left he.not_lt).2
    exact hf.1.lt_iff_lt.mp ((rows M).reflect_lt r)
  · intro i j hij
    obtain ⟨a, ha, b, hb, ca, cb, v⟩ := h.colCross _ (gin i) _ (gin j) hij
    obtain ⟨x, rfl⟩ := gon _ ha
    obtain ⟨y, rfl⟩ := gon _ hb
    change col M (g i) + 1 = col M (g j) at hij
    refine ⟨x,y,ca,cb,hf.1.lt_iff_lt.mp ((pos_lt M (g y) (g x)).mpr ?_)⟩
    exact v.lt_or_eq.imp_right fun he => ⟨he, by omega⟩

theorem decode : Set.InjOn (pattern (top M)) {S | Witnesses M S} :=
  fun _ hs _ ht => injective_grid (cell_injective M) (grid M hs) (grid M ht)

end
end Patterns.Marked
