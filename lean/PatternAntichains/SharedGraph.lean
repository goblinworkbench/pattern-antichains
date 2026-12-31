import PatternAntichains.WiredSolution
import PatternAntichains.SharpThreshold

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
local notation "I" => C × V
local notation "d" => Fintype.card (C × V)

/- A deterministic fallback for the scalar length test. The actual
chain cap used by the grid can be much smaller. -/
omit [DecidableEq C] [DecidableEq V] in
theorem Blueprint.limit_le : B.limit ≤ m+n := by
  apply longest_le
  intro S sub h
  let f := fun e : ℕ × ℕ => e.1+e.2
  have inj : Set.InjOn f ↑S := by
    intro e he u hu eq
    have a := h e he u hu
    have b := h u hu e he
    unfold f at eq
    exact Prod.ext (by omega) (by omega)
  rw [← card_image_of_injOn inj]
  have r : S.image f ⊆ range (m+n) := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (sub he)
    exact mem_range.mpr (Nat.add_lt_add i.isLt j.isLt)
  exact (card_le_card r).trans_eq (card_range _)

theorem choose_graph (P : Graph C V → Prop) (err : Word l → Graph C V → ℝ)
    (h : ∀ a g, 0 ≤ err a g) {R : ℝ}
    (small : (∑ a, ∑ g, prob g * err a g) < (∑ g with P g, prob g)*R) :
    ∃ g, P g ∧ ∑ a, err a g < R := by
  by_contra! no
  apply small.not_ge
  rw [sum_comm,Finset.sum_mul]
  refine (sum_le_sum (g := fun g => prob g * ∑ a, err a g)
    (fun g hg => mul_le_mul_of_nonneg_left (no g (mem_filter.mp hg).2)
      (prob_nonneg _))).trans ?_
  simp_rw [Finset.mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ =>
    sum_nonneg fun a _ => mul_nonneg (prob_nonneg _) (h a g)

theorem Circuit.shared (P : Graph C V → Prop) (t : Word l → ℝ) {γ R : ℝ}
    (h : (∑ a, (W.trial a).errors (t a) γ) < (∑ g with P g, prob g)*R) :
    ∃ g, P g ∧ (∑ a, (W.trial a).tails g (t a) γ) < R := by
  refine choose_graph P (fun a g => (W.trial a).tails g (t a) γ) ?_ h
  intro a g
  change 0 ≤ (W.trial a).tails g (t a) γ
  rw [Model.tail_count]
  positivity

theorem Circuit.common (t : Word l → ℝ) {γ δ : ℝ}
    (h : ∀ a, (W.trial a).errors (t a) γ < δ) :
    ∃ g, (W.grid g).limit ≤ l+d+d ∧
      (∑ a, (W.trial a).tails g (t a) γ) < 2^l*δ := by
  have u : (∑ a, (W.trial a).errors (t a) γ) < 2^l*δ := by
    have z := sum_lt_sum_of_nonempty (s := univ) (f := fun a => (W.trial a).errors (t a) γ)
      (g := fun _ => δ) univ_nonempty (fun a _ => h a)
    simpa [Word,Fintype.card_finset] using z
  obtain ⟨g,_,k⟩ := W.shared (fun _ => True) t (γ := γ) (R := 2^l*δ)
    (by simpa [prob_sum] using u)
  exact ⟨g,(W.grid g).limit_le,k⟩

end
end Patterns.Array
