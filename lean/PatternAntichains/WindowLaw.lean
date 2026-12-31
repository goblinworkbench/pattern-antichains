import PatternAntichains.LayerLaw

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/- Lengths in a comparison window. No equal weighting of levels is used. -/
variable {N : ℕ} (f : Fin l → Fin N) (A : Word l) (J : Finset ℕ)
variable (P : Finset (Fin N) → Prop)

def window := J.biUnion (slice f A)
def badAt (k) := ((slice f A k).filter (fun U => ¬P U)).card

theorem mem_window (U) :
    U ∈ window f A J ↔ seen f U = A ∧ U.card ∈ J := by
  simp only [window,mem_biUnion,mem_slice]
  constructor
  · rintro ⟨k,h,a,e⟩
    exact ⟨a,e.symm ▸ h⟩
  rintro ⟨a,b⟩
  exact ⟨_,b,a,rfl⟩

theorem window_size :
    (window f A J).card = ∑ k ∈ J, (slice f A k).card := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun x hi hj =>
    ne (((mem_slice f A x i).mp hi).2.symm.trans ((mem_slice f A x j).mp hj).2)

theorem test_window [DecidablePred P] :
    ((window f A J).filter P).card = ∑ k ∈ J, ((slice f A k).filter P).card := by
  rw [window,filter_biUnion]
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun x hi hj =>
    ne (((mem_slice f A x i).mp (mem_filter.mp hi).1).2.symm.trans
      ((mem_slice f A x j).mp (mem_filter.mp hj).1).2)

theorem partition_slice (k) :
    ((slice f A k).filter P).card + badAt f A P k = (slice f A k).card :=
  by
    unfold badAt
    rw [← card_union_of_disjoint (by exact disjoint_filter_filter_neg _ _ _),filter_union_filter_neg_eq]

theorem down_ratio (h : Function.Injective f) (up : Monotone P)
    {i j} (a : A.card ≤ i) (b : i ≤ j) :
    badAt f A P j * (slice f A i).card ≤ badAt f A P i * (slice f A j).card := by
  have u := conditional_ratio P f A h up a b
  have v := congrArg (· * (slice f A j).card) (partition_slice f A P i)
  have w := congrArg (· * (slice f A i).card) (partition_slice f A P j)
  simp only [add_mul] at v w
  rw [mul_comm (slice f A j).card] at w
  omega

theorem high_length (h : Function.Injective f) (up : Monotone P)
    {k} (sep : ∀ i ∈ J, A.card ≤ i ∧ i ≤ k) :
    badAt f A P k * (window f A J).card ≤
      ((window f A J).filter fun U => ¬P U).card * (slice f A k).card := by
  rw [window_size,test_window,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun i hi => down_ratio f A P h up (sep i hi).1 (sep i hi).2

theorem low_length (h : Function.Injective f) (up : Monotone P)
    {k} (a : A.card ≤ k) (sep : ∀ i ∈ J, k ≤ i) :
    ((slice f A k).filter P).card * (window f A J).card ≤
      ((window f A J).filter P).card * (slice f A k).card := by
  rw [window_size,test_window,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun i hi => conditional_ratio P f A h up a (sep i hi)

theorem upper_fraction {u v x y : ℕ} {δ : ℝ} (h : u * x ≤ y * v)
    (hx : 0 < x) (small : (y:ℝ) ≤ δ*x) : (u:ℝ) ≤ δ*v := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hx : 0 < (x:ℝ))
  exact (show (u:ℝ)*x ≤ y*(v:ℝ) by exact_mod_cast h).trans
    ((mul_le_mul_of_nonneg_right small (Nat.cast_nonneg v)).trans_eq (by ring))

end
end Patterns.Array
