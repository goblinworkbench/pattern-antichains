import PatternAntichains.Dial
import PatternAntichains.Apportion

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

variable {I : Type} [Fintype I] {j : ℕ}

def ordinary (h : 0 < n) (s : Finset I) : Pool I (n+1) where
  labels i := if i ∈ s then univ else univ.erase (Fin.last n)
  exists_label i := by
    split
    · exact univ_nonempty
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega

omit [Fintype I] in
theorem ordinary_card (h : 0 < n) (s : Finset I) (i : I) :
    ((ordinary h s).labels i).card = if i ∈ s then n+1 else n := by
  unfold ordinary
  simp only
  split <;> simp [card_erase_of_mem]

omit [Fintype I] in
theorem ordinary_factor (h : 0 < n) (s T : Finset I) (b : s ⊆ T) (y : ℝ) :
    ∏ i ∈ T, factor y ((ordinary h s).labels i).card =
      factor y (n+1)^s.card * factor y n^(T.card-s.card) := by
  rw [← prod_sdiff b,mul_comm]
  congr 1
  · rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [ordinary_card,if_pos hi]
  rw [← card_sdiff_of_subset b,← prod_const]
  exact prod_congr rfl fun i hi => by rw [ordinary_card,if_neg (mem_sdiff.mp hi).2]

theorem ordinary_split [DecidableEq I] (i : I) (u : j ≤ 2*Fintype.card I-1) :
    ∃ s t : Finset I, t ⊆ univ.erase i ∧ s.card+t.card=j := by
  obtain ⟨s,_,a⟩ := exists_subset_card_eq (s := (univ:Finset I))
    (show min j (Fintype.card I) ≤ (univ:Finset I).card by rw [card_univ]; omega)
  obtain ⟨t,b,c⟩ := exists_subset_card_eq (s := univ.erase i)
    (show j-min j (Fintype.card I) ≤ (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega)
  exact ⟨s,t,b,by omega⟩

theorem fair_factor (X : Pool I (n+1)) (h : 0 < n) :
    X.side ((1/(n:ℝ))^2) = ∏ i, factor (1/n) (X.labels i).card := by
  simp only [Pool.side,factor,Real.sqrt_sq (by positivity : 0 ≤ 1/(n:ℝ))]

theorem fair_q {k : ℕ} (sz : n = 2^k) :
    (1/2:ℝ)^(2*k) = (1/(n:ℝ))^2 := by
  subst n
  push_cast
  rw [mul_comm,pow_mul,div_pow,one_pow]

theorem ordinary_product [DecidableEq I] (h : 0 < n) (s t : Finset I) (i : I) (g : t ⊆ univ.erase i)
    (X : Pool I (n+1)) (e : ∀ j, j ≠ i → X.labels j = (ordinary h t).labels j) (v : ℝ) :
    (ordinary h s).side ((1/(n:ℝ))^2) * X.side ((1/(n:ℝ))^2) * exp (-v) =
    bulk n (2*Fintype.card I-1) (s.card+t.card) v * factor (1/n) (X.labels i).card := by
  rw [fair_factor _ h,fair_factor X h,ordinary_factor h s univ (subset_univ _),
    ← prod_erase_mul _ _ (mem_univ i)]
  have b : ∏ j ∈ univ.erase i, factor (1/n) (X.labels j).card =
      ∏ j ∈ univ.erase i, factor (1/n) ((ordinary h t).labels j).card :=
    prod_congr rfl (fun j hj => by rw [e j (mem_erase.mp hj).1])
  rw [b,ordinary_factor h t _ g,bulk,card_erase_of_mem (mem_univ _),card_univ,pow_add]
  have j := card_le_univ s
  have k := card_le_card g
  rw [card_erase_of_mem (mem_univ _),card_univ] at k
  rw [show 2*Fintype.card I-1-(s.card+t.card) =
    (Fintype.card I-s.card)+(Fintype.card I-1-t.card) by omega,pow_add]
  ring

end
end Patterns.Array
