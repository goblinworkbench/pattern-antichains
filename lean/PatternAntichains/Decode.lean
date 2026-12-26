import PatternAntichains.Basic

namespace Patterns
open Finset
noncomputable section

/-- No skipped line below any occupied line. A boundary has the specified
sign, with the opposite sign inside a line. Lines start at zero. -/
structure Runs {n : ℕ} (L : Fin n → ℕ) (boundary : Fin n → Fin n → Prop) : Prop where
  sorted : Monotone L
  full : ∀ i k, k ≤ L i → ∃ j, L j = k
  turn : ∀ i j : Fin n, i.val + 1 = j.val → (L i < L j ↔ boundary i j)

private theorem run_step {n : ℕ} {L : Fin (n+1) → ℕ} {b : Fin (n+1) → Fin (n+1) → Prop}
    (h : Runs L b) (i : Fin n) : L i.succ ≤ L i.castSucc + 1 := by
  by_contra! he
  obtain ⟨j,hj⟩ := h.full i.succ (L i.castSucc + 1) he.le
  rcases le_or_gt j i.castSucc with hj'|hj'
  · have := h.sorted hj'
    omega
  · have := h.sorted (show i.succ ≤ j from hj')
    omega

theorem runs_unique {n : ℕ} {L K : Fin n → ℕ} {b : Fin n → Fin n → Prop}
    (h : Runs L b) (g : Runs K b) : L = K := by
  funext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      obtain ⟨j,hj⟩ := h.full 0 0 (Nat.zero_le _)
      obtain ⟨k,hk⟩ := g.full 0 0 (Nat.zero_le _)
      have := h.sorted (Fin.zero_le j)
      have := g.sorted (Fin.zero_le k)
      omega
    | succ i ih =>
      have h1 := run_step h i
      have h2 := run_step g i
      have h3 := h.sorted (Fin.castSucc_lt_succ i).le
      have h4 := g.sorted (Fin.castSucc_lt_succ i).le
      have h5 := (h.turn i.castSucc i.succ rfl).trans (g.turn _ _ rfl).symm
      omega

abbrev Cell := ℕ × ℕ

/-- In position order the rows are decreasing runs. In value order the
columns are increasing runs of the inverse. -/
def Decodable (β : Pattern) (cells : Fin β.len → Cell) : Prop :=
  Runs (fun i => (cells i).1) (fun i j => β.perm i < β.perm j) ∧
  Runs (fun i => (cells (β.perm.symm i)).2) (fun i j => β.perm.symm j < β.perm.symm i)

theorem decode_cells {β : Pattern} {f g : Fin β.len → Cell}
    (hf : Decodable β f) (hg : Decodable β g) : f = g := by
  funext i
  apply Prod.ext
  · exact congrFun (runs_unique hf.1 hg.1) i
  · simpa using congrFun (runs_unique hf.2 hg.2) (β.perm i)

variable {π : Pattern}

def CoveredRuns (layout : Fin π.len → Cell) (S : Positions π) : Prop :=
  Decodable (pattern π S) (layout ∘ S.orderEmbOfFin rfl)

private theorem occurrence_runs {layout : Fin π.len → Cell} {S : Positions π}
    (h : CoveredRuns layout S) {β : Pattern} (he : pattern π S = β) :
    ∃ f : Fin β.len → Fin π.len, univ.image f = S ∧ Decodable β (layout ∘ f) := by
  subst β
  exact ⟨_,S.image_orderEmbOfFin_univ rfl,h⟩

/-- Injectivity on the actual position sets of a top, including the empty set. -/
theorem decode_positions {layout : Fin π.len → Cell} (hi : Function.Injective layout)
    {S T : Positions π} (hs : CoveredRuns layout S) (ht : CoveredRuns layout T)
    (he : pattern π S = pattern π T) : S = T := by
  obtain ⟨f,hf,hf'⟩ := occurrence_runs hs he
  obtain ⟨g,hg,hg'⟩ := occurrence_runs ht rfl
  have heq : f = g := funext fun i => hi (congrFun (decode_cells hf' hg') i)
  rw [heq] at hf
  exact hf.symm.trans hg

/-- One pair in the required order anywhere across each neighboring pair
of lines suffices. The actual last and first entries need not be named. -/
structure LineCover {n : ℕ} {α : Type} [LinearOrder α]
    (L : Fin n → ℕ) (key : Fin n → α) : Prop where
  sorted : Monotone L
  full : ∀ i k, k ≤ L i → ∃ j, L j = k
  inside : ∀ i j, i < j → L i = L j → key j < key i
  cross : ∀ i j, L i + 1 = L j →
    ∃ a b, L a = L i ∧ L b = L j ∧ key a < key b

theorem runs_of_cover {n : ℕ} {α : Type} [LinearOrder α]
    {L : Fin n → ℕ} {key : Fin n → α} (h : LineCover L key) :
    Runs L (fun i j => key i < key j) := by
  refine ⟨h.sorted,h.full,?_⟩
  intro i j hij
  have hn : ∀ k : Fin n, k ≤ i ∨ j ≤ k := by intro k; omega
  have hi : i < j := by omega
  constructor
  · intro hl
    have he : L i + 1 = L j := by
      obtain ⟨k,hk⟩ := h.full j (L i + 1) hl
      rcases hn k with hh|hh <;> have := h.sorted hh <;> omega
    obtain ⟨a,b,ha,hb,hab⟩ := h.cross i j he
    have hai : a ≤ i := (hn a).resolve_right (fun hja => by have := h.sorted hja; omega)
    have hjb : j ≤ b := (hn b).resolve_left (fun hbi => by have := h.sorted hbi; omega)
    have h1 : key i ≤ key a := by
      rcases hai.eq_or_lt with rfl|hlt
      · exact le_rfl
      · exact (h.inside _ _ hlt ha).le
    have h2 : key b ≤ key j := by
      rcases hjb.eq_or_lt with rfl|hlt
      · exact le_rfl
      · exact (h.inside _ _ hlt hb.symm).le
    exact h1.trans_lt (hab.trans_le h2)
  · intro hk
    exact (h.sorted hi.le).lt_of_ne fun he => hk.not_gt (h.inside i j hi he)

def GridCover (β : Pattern) (cells : Fin β.len → Cell) : Prop :=
  LineCover (fun i => (cells i).1) β.perm ∧
  LineCover (fun i => (cells (β.perm.symm i)).2) (fun i => OrderDual.toDual (β.perm.symm i))

theorem grid_runs {β : Pattern} {cells : Fin β.len → Cell} (h : GridCover β cells) :
    Decodable β cells := ⟨runs_of_cover h.1,runs_of_cover h.2⟩

def CoveredGrid (layout : Fin π.len → Cell) (S : Positions π) : Prop :=
  GridCover (pattern π S) (layout ∘ S.orderEmbOfFin rfl)

theorem injective_grid {layout : Fin π.len → Cell} (hi : Function.Injective layout) :
    Set.InjOn (pattern π) {S | CoveredGrid layout S} :=
  fun _ hs _ ht he => decode_positions hi (grid_runs hs) (grid_runs ht) he
