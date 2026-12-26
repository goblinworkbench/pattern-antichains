import PatternAntichains.Basic

/-! The deterministic small-component exclusion in the near-pair count. -/
namespace Patterns
open Function
noncomputable section

structure TableSystem (L R : Type) where
  edge : L → R → Prop
  left : L → ℕ → Prop
  right : R → ℕ → Prop
  site : L → R → ℕ → ℕ → Prop

namespace TableSystem
variable {L R : Type} [DecidableEq L] [DecidableEq R] {P : TableSystem L R}
variable {x u : L → ℕ} {y v : R → ℕ}

def Solves (P : TableSystem L R) (x : L → ℕ) (y : R → ℕ) :=
  (∀ i, P.left i (x i)) ∧ (∀ j, P.right j (y j)) ∧
    ∀ i j, P.edge i j → P.site i j (x i) (y j)

structure Canonical (P : TableSystem L R) (x : L → ℕ) (y : R → ℕ) : Prop where
  valid : P.Solves x y
  singleLeft : ∀ i a, a < x i → ¬P.Solves (update x i a) y
  singleRight : ∀ j b, b < y j → ¬P.Solves x (update y j b)
  double : ∀ i j a b, P.edge i j → a < x i → b ≠ y j →
    ¬P.Solves (update x i a) (update y j b)

private theorem switch_left (h : P.Canonical x y) (g : P.Solves u v) (i : L)
    (hagree : ∀ j, P.edge i j → y j = v j) : x i ≤ u i := by
  by_contra! hl
  apply h.singleLeft i (u i) hl
  refine ⟨?_,h.valid.2.1,?_⟩
  · intro a
    by_cases he : a = i
    · subst a; simpa using g.1 i
    · simpa [update_of_ne he] using h.valid.1 a
  · intro a b hab
    by_cases he : a = i
    · subst a; rw [update_self,hagree b hab]; exact g.2.2 _ _ hab
    · rw [update_of_ne he]; exact h.valid.2.2 _ _ hab

private theorem switch_right (h : P.Canonical x y) (g : P.Solves u v) (j : R)
    (hagree : ∀ i, P.edge i j → x i = u i) : y j ≤ v j := by
  by_contra! hl
  apply h.singleRight j (v j) hl
  refine ⟨h.valid.1,?_,?_⟩
  · intro b
    by_cases he : b = j
    · subst b; simpa using g.2.1 j
    · simpa [update_of_ne he] using h.valid.2.1 b
  · intro a b hab
    by_cases he : b = j
    · subst b; rw [update_self,hagree a hab]; exact g.2.2 _ _ hab
    · rw [update_of_ne he]; exact h.valid.2.2 _ _ hab

private theorem switch_pair (h : P.Canonical x y) (g : P.Solves u v) {i : L} {j : R}
    (he : P.edge i j) (hr : y j ≠ v j)
    (ha : ∀ b, P.edge i b → b ≠ j → y b = v b)
    (hb : ∀ a, P.edge a j → a ≠ i → x a = u a) : x i ≤ u i := by
  by_contra! hl
  apply h.double i j (u i) (v j) he hl hr.symm
  refine ⟨?_,?_,?_⟩
  · intro a
    by_cases eq : a = i
    · subst a; simpa using g.1 i
    · simpa [update_of_ne eq] using h.valid.1 a
  · intro b
    by_cases eq : b = j
    · subst b; simpa using g.2.1 j
    · simpa [update_of_ne eq] using h.valid.2.1 b
  · intro a b hab
    by_cases ea : a = i <;> by_cases eb : b = j
    · subst a b; simpa using g.2.2 _ _ hab
    · subst a; rw [update_self,update_of_ne eb,ha b hab eb]; exact g.2.2 _ _ hab
    · subst b; rw [update_of_ne ea,update_self,hb a hab ea]; exact g.2.2 _ _ hab
    · rw [update_of_ne ea,update_of_ne eb]; exact h.valid.2.2 _ _ hab

/-- In the disagreement graph every vertex has a neighbor and every edge
has a further neighbor at one endpoint. -/
theorem no_small_components (h : P.Canonical x y) (g : P.Canonical u v) :
    (∀ i, x i ≠ u i → ∃ j, P.edge i j ∧ y j ≠ v j) ∧
    (∀ j, y j ≠ v j → ∃ i, P.edge i j ∧ x i ≠ u i) ∧
    (∀ i j, P.edge i j → x i ≠ u i → y j ≠ v j →
      (∃ b, P.edge i b ∧ b ≠ j ∧ y b ≠ v b) ∨
      (∃ a, P.edge a j ∧ a ≠ i ∧ x a ≠ u a)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_contra! he
    exact hi (le_antisymm (switch_left h g.valid i he)
      (switch_left g h.valid i fun j hj => (he j hj).symm))
  · intro j hj
    by_contra! he
    exact hj (le_antisymm (switch_right h g.valid j he)
      (switch_right g h.valid j fun i hi => (he i hi).symm))
  · intro i j he hi hj
    by_contra! hh
    exact hi (le_antisymm (switch_pair h g.valid he hj hh.1 hh.2)
      (switch_pair g h.valid he hj.symm (fun b hb eb => (hh.1 b hb eb).symm)
        (fun a ha ea => (hh.2 a ha ea).symm)))
