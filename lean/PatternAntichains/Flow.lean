import PatternAntichains.Deletion

/-! Count edges of the Boolean lattice, with the lower endpoint weighted by
membership in the upward closure of the antichain. -/
namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

variable {A : Finset Pattern}

def closureIn (σ π : Pattern) (A : Finset Pattern) :=
  (interval σ π).filter fun β => ∃ α ∈ A, α ≤ β

theorem closure_sub (σ π : Pattern) (A : Finset Pattern) :
    closureIn σ π A ⊆ interval σ π := filter_subset _ _

theorem sub_closure (ha : A ⊆ interval σ π) : A ⊆ closureIn σ π A :=
  fun β hb => mem_filter.mpr ⟨ha hb,β,hb,le_rfl⟩

def mass (σ π : Pattern) (A : Finset Pattern) (S : Positions π) : ℝ :=
  if pattern π S ∈ A then weight σ π S else 0

def size (A : Finset Pattern) (k : ℕ) : ℝ := (level A k).card

theorem size_mono {B : Finset Pattern} (h : A ⊆ B) (k : ℕ) : size A k ≤ size B k :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem size_nonneg (A : Finset Pattern) (k : ℕ) : 0 ≤ size A k := Nat.cast_nonneg _

private theorem edge_sum (π : Pattern) (k : ℕ) (f : Positions π → ℝ) :
    ∑ S ∈ layer π (k+1), ∑ x ∈ S, f (S.erase x) =
      ((π.len - k : ℕ) : ℝ) * ∑ T ∈ layer π k, f T := by
  calc
    _ = ∑ T ∈ layer π k, ∑ _x ∈ Tᶜ, f T := by
      rw [sum_sigma',sum_sigma']
      let d (p : (_ : Positions π) × Fin π.len) :
          (_ : Positions π) × Fin π.len := ⟨p.1.erase p.2,p.2⟩
      let u (p : (_ : Positions π) × Fin π.len) :
          (_ : Positions π) × Fin π.len := ⟨insert p.2 p.1,p.2⟩
      apply sum_bij' (fun p _ => d p) (fun p _ => u p)
      · rintro ⟨s,x⟩ h
        obtain ⟨hs,hx⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_layer.mpr (by
          change (s.erase x).card = k
          rw [card_erase_of_mem hx,mem_layer.mp hs,Nat.add_sub_cancel]),
          mem_compl.mpr (notMem_erase _ _)⟩
      · rintro ⟨s,x⟩ h
        obtain ⟨hs,hx⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_layer.mpr (by
          change (insert x s).card = k+1
          rw [card_insert_of_notMem (mem_compl.mp hx),mem_layer.mp hs]),mem_insert_self _ _⟩
      · rintro ⟨s,x⟩ h
        simp only [u,d,insert_erase (mem_sigma.mp h).2]
      · rintro ⟨s,x⟩ h
        simp only [u,d,erase_insert (mem_compl.mp (mem_sigma.mp h).2)]
      · intros; rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,mem_layer.mp hT]

private theorem edge (ha : A ⊆ interval σ π) (han : Anti A) (S : Positions π)
    (x : Fin π.len) (hx : x ∈ S) :
    mass σ π (closureIn σ π A) (S.erase x) + mass σ π A S ≤
      mass σ π (closureIn σ π A) S + max (weight σ π (S.erase x) - weight σ π S) 0 := by
  let U := closureIn σ π A
  have hn : 0 ≤ mass σ π U S := by
    unfold mass
    split
    · exact weight_nonneg _ _ _
    · exact le_rfl
  by_cases h : pattern π (S.erase x) ∈ U
  · obtain ⟨hp,α,hα,hle⟩ := mem_filter.mp h
    have hm := pattern_mono (π := π) (erase_subset x S)
    have hc : pattern π S ∈ U := mem_filter.mpr
      ⟨mem_interval.mpr ⟨(mem_interval.mp hp).1.trans hm,pattern_le _ _⟩,α,hα,hle.trans hm⟩
    have hno : pattern π S ∉ A := by
      intro he
      have heq := han.eq hα he (hle.trans hm)
      have hl := length_le hle
      rw [heq,pattern_len,pattern_len,card_erase_of_mem hx] at hl
      have := card_pos.mpr ⟨x,hx⟩
      omega
    unfold mass
    rw [if_pos h,if_neg hno,if_pos hc,add_zero,add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  · unfold mass
    rw [if_neg h,zero_add]
    apply le_add_of_le_of_nonneg _ (le_max_right _ _)
    by_cases he : pattern π S ∈ A
    · rw [if_pos he,if_pos (sub_closure ha he)]
    · rw [if_neg he]
      exact hn

/-- H counts distinct eligible patterns above the antichain. The term on the
right pays for mergers under deletion. -/
theorem adjacent (ha : A ⊆ interval σ π) (han : Anti A) (k : ℕ) :
    ((π.len - k : ℕ) : ℝ) * size (closureIn σ π A) k +
      ((k : ℝ)+1) * size A (k+1) ≤
    ((k : ℝ)+1) * size (closureIn σ π A) (k+1) + (π.len.choose (k+1) : ℝ) := by
  let U := closureIn σ π A
  have h := sum_le_sum (s := layer π (k+1)) fun S _ =>
    sum_le_sum (s := S) (edge ha han S)
  simp only [sum_add_distrib] at h
  have fix (B : Finset Pattern) (hb : B ⊆ interval σ π) :
      (∑ S ∈ layer π (k+1), ∑ _x ∈ S, mass σ π B S) =
        ((k : ℝ)+1) * size B (k+1) := by
    unfold size
    rw [← sum_hit B hb,mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [sum_const,nsmul_eq_mul,mem_layer.mp hS,Nat.cast_add,Nat.cast_one]
    rfl
  have old : ∑ S ∈ layer π (k+1), ∑ x ∈ S, mass σ π U (S.erase x) =
      ((π.len - k : ℕ) : ℝ) * size U k := by
    rw [edge_sum]
    exact congrArg _ (sum_hit U (closure_sub _ _ _) k)
  rw [old,fix A ha,fix U (closure_sub _ _ _)] at h
  exact h.trans (add_le_add le_rfl ((deletion_sum _ _ _).trans (sub_le_self _ (by positivity))))
