import PatternAntichains.Potential

namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

open Real (log)
variable {A : Finset Pattern} {q : ℝ}

def used (A : Finset Pattern) (k : ℕ) : ℕ :=
  ∑ j ∈ range (k+1), if j ∈ lengths A then 1 else 0

def paid (A : Finset Pattern) (k : ℕ) :=
  ∑ j ∈ range (k+1), size A j

theorem size_zero (h : k ∉ lengths A) : size A k = 0 := by
  have he : level A k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro β hb
    exact h (mem_image.mpr ⟨β,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  simp [size,he]

theorem used_le (A : Finset Pattern) (k : ℕ) : used A k ≤ (lengths A).card := by
  unfold used
  rw [sum_boole,Nat.cast_id]
  exact card_le_card fun i hi => (mem_filter.mp hi).2

theorem paid_all (ha : A ⊆ interval σ π) : paid A π.len = (A.card : ℝ) := by
  have hm : ∀ β ∈ A, β.len ∈ range (π.len+1) :=
    fun β hb => mem_range.mpr (Nat.lt_succ_of_le (length_le (mem_interval.mp (ha hb)).2))
  simpa [paid,size,level] using sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))

theorem running (hs : σ ≤ π) (ha : A ⊆ interval σ π) (han : Anti A)
    (hq : 0 < q) (hk : k ≤ π.len) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ central π.len ∧ (used A k = 0 → t = 0) ∧
    paid A k + price π.len k * max (t - volume σ π A k) 0 ≤
      potential (largest σ π) q t + credit (largest σ π) q (used A k) +
        ∑ i ∈ range k, cost π.len i := by
  have hR : (0 : ℝ) < largest σ π := by exact_mod_cast largest_pos hs
  induction k with
  | zero =>
    have he : price π.len 0 = 1 := by simp [price,cap,bin]
    have hle : size A 0 ≤ volume σ π A 0 := by
      unfold volume
      rw [he,div_one]
      exact size_mono (sub_closure ha) _
    refine ⟨size A 0,size_nonneg _ _,hle.trans (volume_le _ _ _ hk),?_,?_⟩
    · intro hu
      apply size_zero
      intro h
      unfold used at hu
      rw [sum_range_succ,if_pos h] at hu
      omega
    · have hc := volume_price_le σ π A hk
      rw [he,one_mul] at hc
      have hh := potential_start hR hq (size_nonneg A 0) (le_refl (1 : ℝ))
        (by rw [one_mul]; exact hle.trans hc)
      rw [one_mul] at hh
      have hn : 0 ≤ credit (largest σ π) q (used A 0) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hR.le (fee_nonneg hq))
      simpa [paid,max_eq_right (sub_nonpos.mpr hle)] using hh.trans (le_add_of_nonneg_right hn)
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    obtain ⟨t,ht,htb,ht0,ih⟩ := ih hk'
    obtain ⟨z,htz,hzb,hzv,hzx,hclip⟩ :=
      clip (price_pos hk) (price_step hk) (size_nonneg A (k+1))
        (div_nonneg (bin_pos hk').le (by positivity)) (move ha han hk) htb (volume_le _ _ _ hk)
    have hu : used A (k+1) = used A k + if k+1 ∈ lengths A then 1 else 0 :=
      sum_range_succ _ _
    refine ⟨z,ht.trans htz,hzb,?_,?_⟩
    · intro h
      rw [hu] at h
      split at h
      · omega
      · rename_i hno
        exact (hzx (size_zero hno)).trans (ht0 (by omega))
    · have hstep :
          potential (largest σ π) q t + credit (largest σ π) q (used A k) +
            price π.len (k+1)*(z-t) ≤
          potential (largest σ π) q z + credit (largest σ π) q (used A (k+1)) := by
        rw [hu]
        split
        · apply pay_step hR hq ht0 htz (price_le _ _)
          exact hzv.imp_right fun h =>
            (mul_le_mul_of_nonneg_left h (price_pos hk).le).trans (volume_price_le _ _ _ hk)
        · rename_i hno
          simp [hzx (size_zero hno)]
      rw [show paid A (k+1) = paid A k + size A (k+1) from sum_range_succ _ _,
        sum_range_succ]
      unfold cost at *
      linarith only [ih,hstep,hclip]

theorem master (hs : σ ≤ π) (ha : A ⊆ interval σ π) (han : Anti A)
    (hq : 0 < q) {r : ℕ} (hr : (lengths A).card ≤ r) :
    (A.card : ℝ) ≤ (largest σ π : ℝ) + (largest σ π : ℝ)*q*
      (log (central π.len) - log (largest σ π)) +
      credit (largest σ π) q r + ∑ i ∈ range π.len, cost π.len i := by
  obtain ⟨t,_,ht,_,h⟩ := running hs ha han hq (le_refl π.len)
  have hR : (0 : ℝ) < largest σ π := by exact_mod_cast largest_pos hs
  have hB : (largest σ π : ℝ) ≤ central π.len := Nat.cast_le.mpr (largest_le_middle _ _)
  rw [paid_all ha] at h
  exact (le_add_of_nonneg_right (mul_nonneg (price_pos (le_refl π.len)).le (le_max_right (t-volume σ π A π.len) 0))).trans
    (h.trans (add_le_add (add_le_add (potential_end hR hq ht hB)
      (credit_mono hR hq ((used_le _ _).trans hr))) le_rfl))
