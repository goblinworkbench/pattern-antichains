import PatternAntichains.Counting

namespace Patterns
open Finset
open scoped Classical
noncomputable section
variable {σ π β : Pattern} {k : ℕ}

/-- Number of occurrences that leave the specified position set. -/
def count {X : Type} [DecidableEq X] (A : Finset X) (d : X → X) (y : X) : ℝ :=
  ((A.filter fun x => d x = y).card : ℝ)

private theorem collision {X : Type} [DecidableEq X] (A B : Finset X) (d : X → X)
    (h : ∀ x ∈ A, d x ∈ B) :
    (A.card : ℝ)^2 ≤ (B.card : ℝ) * ∑ x ∈ A, count A d (d x) := by
  have total : ∑ y ∈ B, count A d y = (A.card : ℝ) := by
    simpa [count] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℝ))
  have pairs : ∑ y ∈ B, count A d y ^ 2 = ∑ x ∈ A, count A d (d x) := by
    rw [← sum_fiberwise_of_maps_to h]
    apply sum_congr rfl
    intro y hy
    rw [sum_eq_card_nsmul (b := count A d y) (fun x hx => by rw [(mem_filter.mp hx).2])]
    simp [count,sq]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,total,pairs] using
    sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (count A d)

private theorem count_one {X : Type} [DecidableEq X] {A : Finset X} (d : X → X) {x : X} (hx : x ∈ A) :
    1 ≤ count A d (d x) := by
  have h : 1 ≤ (A.filter fun y => d y = d x).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold count
  exact_mod_cast h

private theorem one_index (hβ : β ≤ π) (i : Fin β.len) (σ : Pattern) :
    (occ π β).card * max (wt σ π (pattern β (univ.erase i)) - wt σ π β) 0 ≤
      (1 / (occ π β).card : ℝ) *
        ∑ S ∈ occ π β, (count (occ π β) (cut π i) (cut π i S) - 1) := by
  let α := pattern β (univ.erase i)
  let A := occ π β
  let B := occ π α
  let d := cut π i
  have hp : 0 < (A.card : ℝ) := occ_card_pos hβ
  have hq : 0 < (B.card : ℝ) := occ_card_pos ((pattern_le _ _).trans hβ)
  have hm : ∀ S ∈ A, d S ∈ B := fun S hS => mem_occ.mpr (cut_pattern hS i)
  have hn : 0 ≤ ∑ S ∈ A, (count A d (d S) - 1) :=
    sum_nonneg fun S hS => sub_nonneg.mpr (count_one _ hS)
  change (A.card : ℝ) * max (wt σ π α - wt σ π β) 0 ≤ 1 / (A.card : ℝ) * _
  rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
  refine max_le ?_ (mul_nonneg (by positivity) hn)
  by_cases ha : σ ≤ α
  · have hb : σ ≤ β := ha.trans (pattern_le _ _)
    simp only [wt,if_pos ha,if_pos hb]
    change (A.card : ℝ) * (1 / (B.card : ℝ) - 1 / (A.card : ℝ)) ≤
      1 / (A.card : ℝ) * ∑ S ∈ A, (count A d (d S) - 1)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    have hc := collision A B d hm
    field_simp
    nlinarith
  · have hw : 0 ≤ wt σ π β := by unfold wt; split <;> positivity
    rw [show wt σ π α = 0 from if_neg ha]
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hw)).trans
      (mul_nonneg (by positivity) hn)

private theorem only_one {S T : Positions π} (hs : S.card = k) (ht : T.card = k)
    (hne : T ≠ S) {i j : Fin k} (hi : cut π i T = cut π i S)
    (hj : cut π j T = cut π j S) : i = j := by
  by_contra he
  apply hne
  symm
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  by_cases h : x = S.orderEmbOfFin hs i
  · apply cut_subset j T
    rw [hj,cut_eq j hs]
    exact mem_erase.mpr ⟨h ▸ (S.orderEmbOfFin hs).injective.ne he,hx⟩
  · apply cut_subset i T
    rw [hi,cut_eq i hs]
    exact mem_erase.mpr ⟨h,hx⟩

private theorem budget {S : Positions π} (hs : S ∈ occ π β) :
    ∑ i : Fin β.len, (count (occ π β) (cut π i) (cut π i S) - 1) ≤
      ((occ π β).card : ℝ) - 1 := by
  let A := occ π β
  have len : ∀ T ∈ A, T.card = β.len := fun T ht => congrArg Pattern.len (mem_occ.mp ht)
  have eq (i : Fin β.len) :
      count A (cut π i) (cut π i S) - 1 =
        ∑ T ∈ A.erase S, (if cut π i T = cut π i S then (1 : ℝ) else 0) := by
    have hm : S ∈ A.filter (fun x => cut π i x = cut π i S) := mem_filter.mpr ⟨hs,rfl⟩
    rw [sum_boole, filter_erase,card_erase_of_mem hm,
      Nat.cast_sub (card_pos.mpr ⟨S,hm⟩),Nat.cast_one]
    rfl
  change ∑ i : Fin β.len, (count A (cut π i) (cut π i S) - 1) ≤ (A.card : ℝ) - 1
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _T ∈ A.erase S, (1 : ℝ) := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hne,ht⟩ := mem_erase.mp hT
      rw [sum_boole,Nat.cast_le_one]
      apply card_le_one.mpr
      intro i hi j hj
      exact only_one (len _ hs) (len _ ht) hne (mem_filter.mp hi).2 (mem_filter.mp hj).2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hs,
        Nat.cast_sub (card_pos.mpr ⟨S,hs⟩),Nat.cast_one]

def loss (σ π : Pattern) (S : Positions π) : ℝ :=
  ∑ x ∈ S, max (weight σ π (S.erase x) - weight σ π S) 0

private theorem loss_eq {S : Positions π} (hs : S ∈ occ π β) (σ : Pattern) :
    loss σ π S =
      ∑ i : Fin β.len, max (wt σ π (pattern β (univ.erase i)) - wt σ π β) 0 := by
  have h : S.card = β.len := congrArg Pattern.len (mem_occ.mp hs)
  unfold loss
  conv => lhs; arg 1; rw [← S.image_orderEmbOfFin_univ h]
  rw [sum_image (S.orderEmbOfFin h).injective.injOn]
  apply sum_congr rfl
  intro i _
  rw [← cut_eq i h,weight,weight,cut_pattern hs,mem_occ.mp hs]

theorem loss_occ (hβ : β ≤ π) (σ : Pattern) :
    ∑ S ∈ occ π β, loss σ π S ≤ ((occ π β).card : ℝ) - 1 := by
  rw [sum_eq_card_nsmul (fun _ h => loss_eq h σ),nsmul_eq_mul,mul_sum]
  apply le_trans (sum_le_sum fun i _ => one_index hβ i σ)
  rw [← mul_sum,sum_comm]
  have hp := occ_card_pos hβ
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun S hs => budget hs) (by positivity))
  rw [sum_const,nsmul_eq_mul]
  field_simp
  exact le_rfl

theorem deletion_sum (σ π : Pattern) (k : ℕ) :
    ∑ S ∈ layer π k, loss σ π S ≤
      (π.len.choose k : ℝ) - ((level (interval σ π) k).card : ℝ) := by
  let F := (layer π k).image (pattern π)
  have hsub : level (interval σ π) k ⊆ F :=
    fun _ h => image_layer.mpr ⟨(mem_interval.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  rw [group_layer]
  apply le_trans (sum_le_sum fun β hb => loss_occ (image_layer.mp hb).1 σ)
  rw [sum_sub_distrib]
  have he : ∑ β ∈ F, ((occ π β).card : ℝ) = (π.len.choose k : ℝ) := by
    simpa [F] using (group_layer π k (fun _ => 1)).symm
  rw [he,sum_const,nsmul_eq_mul,mul_one]
  exact sub_le_sub_left (by exact_mod_cast card_le_card hsub) _

def dropMean (σ π : Pattern) (k : ℕ) :=
  (∑ S ∈ layer π k, loss σ π S) / (k * (π.len.choose k : ℝ))

def density (σ π : Pattern) (k : ℕ) :=
  ((level (interval σ π) k).card : ℝ) / (π.len.choose k : ℝ)

theorem drop_bound (σ π : Pattern) (hk : 0 < k) (hle : k ≤ π.len) :
    dropMean σ π k ≤ (1 - density σ π k) / k := by
  have hp : 0 < (π.len.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hle
  unfold dropMean density
  rw [mul_comm, ← div_div] -- simplify the two normalizations
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← div_self hp.ne', ← sub_div]
  exact div_le_div_of_nonneg_right (deletion_sum _ _ _) hp.le
