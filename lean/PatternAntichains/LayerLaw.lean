import PatternAntichains.CoinFiber

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

variable {N : ℕ} (s : Finset (Fin N)) (P : Finset (Fin N) → Prop)

def hitsAt (k : ℕ) := ((s.powersetCard k).filter P).card

theorem layer_edge (k : ℕ) (f : Finset (Fin N) → ℕ) :
    (∑ S ∈ s.powersetCard k, ∑ _ ∈ s \ S, f S) =
      ∑ T ∈ s.powersetCard (k+1), ∑ i ∈ T, f (T.erase i) := by
  rw [sum_sigma',sum_sigma']
  let add := fun p : (_ : Finset (Fin N)) × Fin N =>
    (⟨insert p.2 p.1,p.2⟩ : (_ : Finset (Fin N)) × Fin N)
  let del := fun p : (_ : Finset (Fin N)) × Fin N =>
    (⟨p.1.erase p.2,p.2⟩ : (_ : Finset (Fin N)) × Fin N)
  apply sum_bij' (fun p _ => add p) (fun p _ => del p)
  · rintro ⟨S,i⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    obtain ⟨c,d⟩ := mem_sdiff.mp b
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset c u,
      (card_insert_of_notMem d).trans (congrArg (·+1) v)⟩,mem_insert_self _ _⟩
  · rintro ⟨T,i⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans u,by
      change (T.erase i).card = k
      rw [card_erase_of_mem b,v,Nat.add_sub_cancel]⟩,mem_sdiff.mpr ⟨u b,notMem_erase _ _⟩⟩
  · rintro ⟨S,i⟩ h
    simp only [add,del,erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨T,i⟩ h
    simp only [add,del,insert_erase (mem_sigma.mp h).2]
  rintro ⟨S,i⟩ h
  simp only [add,erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

theorem layer_forward (up : Monotone P) (k : ℕ) :
    hitsAt s P k * (s.card-k) ≤ hitsAt s P (k+1) * (k+1) := by
  let f := fun S => if P S then 1 else (0:ℕ)
  have eq (i) : (∑ S ∈ s.powersetCard i, f S) = hitsAt s P i := by
    simp [f,hitsAt]
  rw [← eq,← eq,Finset.sum_mul,Finset.sum_mul]
  calc
    _ = ∑ S ∈ s.powersetCard k, ∑ _ ∈ s \ S, f S := by
      apply sum_congr rfl
      intro S h
      obtain ⟨a,b⟩ := mem_powersetCard.mp h
      rw [sum_const,smul_eq_mul,card_sdiff_of_subset a,b,mul_comm]
    _ = _ := layer_edge s k f
    _ ≤ _ := by
      apply sum_le_sum
      intro T h
      have u : (∑ i ∈ T, f (T.erase i)) ≤ ∑ _ ∈ T, f T := by
        apply sum_le_sum
        intro i _
        by_cases k : P (T.erase i)
        · have t : P T := up (erase_subset _ _) k
          simp [f,k,t]
        simp [f,k]
      rw [sum_const,smul_eq_mul,(mem_powersetCard.mp h).2,mul_comm] at u
      exact u

theorem layer_ratio (up : Monotone P) {i j} (h : i ≤ j) :
    hitsAt s P i * s.card.choose j ≤ hitsAt s P j * s.card.choose i := by
  by_cases hj : s.card < j
  · rw [Nat.choose_eq_zero_of_lt hj,mul_zero]
    exact Nat.zero_le _
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have u := ih (by omega)
    have a := layer_forward s P up k
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
    rw [mul_assoc,Nat.choose_succ_right_eq,← mul_assoc]
    refine (Nat.mul_le_mul_right _ u).trans ?_
    rw [mul_right_comm,mul_right_comm (hitsAt s P (k+1))]
    exact Nat.mul_le_mul_right _ a

variable (f : Fin l → Fin N) (A : Word l)

theorem slice_count (j : Function.Injective f) {k} (hk : A.card ≤ k) :
    ((slice f A k).filter P).card = hitsAt (spare f) (P ∘ attachFree f A) (k-A.card) := by
  rw [slice_decomp f A j hk,filter_image,hitsAt,card_image_of_injOn]
  · rfl
  apply (attach_inj f A).mono
  intro x hx
  simp only [mem_coe,mem_filter,mem_powersetCard] at hx
  exact mem_powerset.mpr hx.1.1

theorem conditional_ratio (h : Function.Injective f) (up : Monotone P)
    {i j} (hi : A.card ≤ i) (ij : i ≤ j) :
    ((slice f A i).filter P).card * (slice f A j).card ≤
      ((slice f A j).filter P).card * (slice f A i).card := by
  rw [slice_count P f A h hi,slice_count P f A h (hi.trans ij),slice_size _ _ h hi,
    slice_size _ _ h (hi.trans ij),← spare_card f h]
  apply layer_ratio _ _ _ (Nat.sub_le_sub_right ij _)
  exact up.comp (show Monotone (attachFree f A) from fun _ _ sub =>
    union_subset_union Subset.rfl sub)

end
end Patterns.Array
