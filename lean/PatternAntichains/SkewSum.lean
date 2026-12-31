import PatternAntichains.Terminal
import Mathlib.Logic.Equiv.Fin.Basic

/-! A concrete skew sum of two permutations and recovery of both
subpatterns when the selected suffix is skew-indecomposable. -/
namespace Patterns.Skew
open Finset
noncomputable section

variable (π τ : Pattern)

def skew : Pattern :=
  ⟨π.len + τ.len, finSumFinEquiv.symm.trans
    ((Equiv.sumCongr π.perm τ.perm).trans ((Equiv.sumComm _ _).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm τ.len π.len)))))⟩

def front : Fin π.len → Fin (skew π τ).len := Fin.castAdd τ.len
def back : Fin τ.len → Fin (skew π τ).len := Fin.natAdd π.len

theorem front_val (i) :
    ((skew π τ).perm (front π τ i)).val = τ.len + (π.perm i).val := by
  simp [skew,front,Nat.add_comm]

theorem back_val (j) : ((skew π τ).perm (back π τ j)).val = (τ.perm j).val := by
  simp [skew,back]

theorem front_matches : Matches (skew π τ) π (front π τ) := by
  refine ⟨fun _ _ h => h,?_⟩
  intro i j
  simp only [Fin.lt_def,front_val,Nat.add_lt_add_iff_left]

theorem back_matches : Matches (skew π τ) τ (back π τ) := by
  refine ⟨fun _ _ h => (Fin.natAdd_lt_natAdd_iff _).mpr h,?_⟩
  intro i j
  simp only [Fin.lt_def,back_val]

theorem split (i : Fin (skew π τ).len) :
    (∃ a, front π τ a = i) ∨ (∃ b, back π τ b = i) :=
  Fin.addCases (m := π.len) (n := τ.len) (motive := fun i =>
    (∃ a, front π τ a = i) ∨ (∃ b, back π τ b = i))
    (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i

theorem cross (a b) :
    front π τ a < back π τ b ∧
    (skew π τ).perm (back π τ b) < (skew π τ).perm (front π τ a) := by
  constructor
  · simp [Fin.lt_def,front,back]
    omega
  · rw [Fin.lt_def,back_val,front_val]
    exact lt_of_lt_of_le (τ.perm b).isLt (Nat.le_add_right _ _)

def suffix : Positions (skew π τ) := univ.image (back π τ)

theorem front_out (i) : front π τ i ∉ suffix π τ := by
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  exact (cross π τ i j).1.ne e.symm

theorem back_in (i) : back π τ i ∈ suffix π τ := mem_image_of_mem _ (mem_univ _)

theorem separated : ∀ i ∉ suffix π τ, ∀ j ∈ suffix π τ,
    i < j ∧ (skew π τ).perm j < (skew π τ).perm i := by
  intro i hi j hj
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  rcases split π τ i with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact cross π τ a b
  · exact (hi (back_in π τ a)).elim

def join (X : Positions π) (Y : Positions τ) : Positions (skew π τ) :=
  X.image (front π τ) ∪ Y.image (back π τ)

theorem join_front (X : Positions π) (Y : Positions τ) :
    join π τ X Y \ suffix π τ = X.image (front π τ) := by
  ext i
  simp only [join,mem_sdiff,mem_union]
  constructor
  · rintro ⟨h|h,k⟩
    · exact h
    · exact (k (image_mono _ (subset_univ _) h)).elim
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ⟨Or.inl (mem_image_of_mem _ ha),front_out π τ a⟩

theorem join_back (X : Positions π) (Y : Positions τ) :
    join π τ X Y ∩ suffix π τ = Y.image (back π τ) := by
  ext i
  simp only [join,mem_inter,mem_union]
  constructor
  · rintro ⟨h|h,k⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (front_out π τ a k).elim
    · exact h
  · exact fun h => ⟨Or.inr h,image_mono _ (subset_univ _) h⟩

/-- Peeling one reserve piece gives the earlier pattern and the reserve
pattern separately, even when the two selected suffix sizes are unknown. -/
theorem peel {X X' : Positions π} {Y Y' : Positions τ} (h : Linked τ Y) (k : Linked τ Y')
    (eq : pattern (skew π τ) (join π τ X Y) = pattern (skew π τ) (join π τ X' Y')) :
    pattern π X = pattern π X' ∧ pattern τ Y = pattern τ Y' := by
  have bottom (U : Positions π) (V : Positions τ) (hv : Linked τ V) :
      Linked (skew π τ) (join π τ U V ∩ suffix π τ) := by
    rw [join_back]
    exact (linked_image (back_matches π τ) V).mpr hv
  have e := split_patterns (separated π τ) (bottom X Y h) (bottom X' Y' k) eq
  simpa only [join_front,join_back,restrict_matches (front_matches π τ),
    restrict_matches (back_matches π τ)] using e

end
end Patterns.Skew
