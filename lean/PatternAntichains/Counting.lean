import PatternAntichains.Checks
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

def layer (π : Pattern) (k : ℕ) : Finset (Positions π) := powersetCard k univ

@[simp] theorem mem_layer {S : Positions π} : S ∈ layer π k ↔ S.card = k := by
  simp [layer]

@[simp] theorem layer_card (π : Pattern) (k : ℕ) :
    (layer π k).card = π.len.choose k := by simp [layer]

def occ (π β : Pattern) := univ.filter fun S => pattern π S = β

@[simp] theorem mem_occ {S : Positions π} : S ∈ occ π β ↔ pattern π S = β := by
  simp [occ]

theorem occ_card_pos (h : β ≤ π) : 0 < ((occ π β).card : ℝ) := by
  obtain ⟨S,hS⟩ := exists_pattern_iff.mpr h
  exact_mod_cast card_pos.mpr ⟨S,mem_occ.mpr hS⟩

def wt (σ π β : Pattern) : ℝ :=
  if σ ≤ β then 1 / (occ π β).card else 0

def weight (σ π : Pattern) (S : Positions π) := wt σ π (pattern π S)

theorem weight_nonneg (σ π : Pattern) (S : Positions π) : 0 ≤ weight σ π S := by
  unfold weight wt
  split <;> positivity

theorem fiber {β : Pattern} (hk : β.len = k) :
    ((layer π k).filter fun S => pattern π S = β) = occ π β := by
  ext S
  simp only [mem_filter,mem_layer,mem_occ,and_iff_right_iff_imp]
  intro h
  exact (pattern_len S).symm.trans ((congrArg Pattern.len h).trans hk)

theorem group_layer (π : Pattern) (k : ℕ) (f : Positions π → ℝ) :
    ∑ S ∈ layer π k, f S =
    ∑ β ∈ (layer π k).image (pattern π), ∑ S ∈ occ π β, f S := by
  symm
  apply sum_image'
  intro S hS
  rw [fiber ((pattern_len S).trans (mem_layer.mp hS))]

theorem image_layer {β : Pattern} :
    β ∈ (layer π k).image (pattern π) ↔ β ≤ π ∧ β.len = k := by
  constructor
  · rintro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    exact ⟨pattern_le _ _,mem_layer.mp hs⟩
  · rintro ⟨h,hk⟩
    obtain ⟨S,rfl⟩ := exists_pattern_iff.mpr h
    exact mem_image.mpr ⟨S,mem_layer.mpr hk,rfl⟩

theorem sum_hit (A : Finset Pattern) (ha : A ⊆ interval σ π) (k : ℕ) :
    ∑ S ∈ layer π k, (if pattern π S ∈ A then weight σ π S else 0) =
      ((level A k).card : ℝ) := by
  rw [group_layer]
  have he : level A k = ((layer π k).image (pattern π)).filter (· ∈ A) := by
    ext β
    simp only [level,mem_filter,image_layer]
    exact ⟨fun h => ⟨⟨(mem_interval.mp (ha h.1)).2,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [he, ← sum_boole]
  apply sum_congr rfl
  intro β hb
  calc
    _ = ∑ _S ∈ occ π β, (if β ∈ A then wt σ π β else 0) := by
      apply sum_congr rfl
      intro S hS
      simp only [weight,mem_occ.mp hS]
    _ = _ := by
      by_cases h : β ∈ A
      · have hp := occ_card_pos (image_layer.mp hb).1
        simp [h,wt,(mem_interval.mp (ha h)).1,hp.ne']
      · simp [h]

theorem sum_weight (σ π : Pattern) (k : ℕ) :
    ∑ S ∈ layer π k, weight σ π S = ((level (interval σ π) k).card : ℝ) := by
  rw [← sum_hit _ (Subset.refl _)]
  apply sum_congr rfl
  intro S _
  by_cases h : σ ≤ pattern π S
  · rw [if_pos (mem_interval.mpr ⟨h,pattern_le _ _⟩)]
  · simp [weight,wt,h]

theorem level_le_choose (σ π : Pattern) (k : ℕ) :
    (level (interval σ π) k).card ≤ π.len.choose k := by
  rw [← layer_card π k]
  refine le_trans (card_le_card ?_) (card_image_le (f := pattern π))
  intro β h
  exact image_layer.mpr ⟨(mem_interval.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem largest_le_middle (σ π : Pattern) :
    largest σ π ≤ π.len.choose (π.len / 2) :=
  Finset.sup_le fun k _ => (level_le_choose σ π k).trans (Nat.choose_le_middle _ _)

/-- The rank is counted from the left in the selected positions. -/
def cut (π : Pattern) {k : ℕ} (i : Fin k) (S : Positions π) : Positions π :=
  if h : S.card = k then S.erase (S.orderEmbOfFin h i) else S

theorem cut_eq (i : Fin k) {S : Positions π} (h : S.card = k) :
    cut π i S = S.erase (S.orderEmbOfFin h i) := dif_pos h

theorem cut_subset (i : Fin k) (S : Positions π) : cut π i S ⊆ S := by
  unfold cut
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem cut_pattern {S : Positions π} (hS : S ∈ occ π β) (i : Fin β.len) :
    pattern π (cut π i S) = pattern β (univ.erase i) := by
  obtain rfl := mem_occ.mp hS
  rw [cut_eq i rfl, ← restrict_matches (matches_pattern π S)]
  congr 1
  rw [image_erase (S.orderEmbOfFin rfl).injective,
    image_orderEmbOfFin_univ]
  rfl
