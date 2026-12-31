import PatternAntichains.PrefixBound
import PatternAntichains.ChooseLabels

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

theorem low_windows (x : Word l → ℝ) {d : ℝ} (p : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ n in atTop, ∀ a : Word l,
      ∃ J : Finset ℕ, (∀ i ∈ J, cut n (x a) ≤ i) ∧
        (∀ i ∈ J, score n i ≤ x a+d) ∧ q*2^n ≤ binMass n a J := by
  let y := fun a => x a + d/2
  have sep (a) : x a < y a := by unfold y; linarith
  obtain ⟨b,_,min⟩ := exists_min_image univ (fun a => allowance l (x a) (y a)) univ_nonempty
  refine ⟨_,allowance_pos (l := l) (sep b),eventually_all.mpr fun a => ?_⟩
  have g : y a < x a+d := by unfold y; linarith
  filter_upwards [window_positive a (sep a),(cut_score (y a)).eventually_lt_const g] with n h k
  refine ⟨Icc (cut n (x a)) (cut n (y a)),fun _ i => (mem_Icc.mp i).1,?_,
    (mul_le_mul_of_nonneg_right (min a (mem_univ a)) (by positivity)).trans h⟩
  intro i hi
  exact (score_mono n (mem_Icc.mp hi).2).trans k.le

def Meets (N r : ℕ) (b Λ : ℝ) := ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧
  (largest σ π:ℝ) < Λ*central N ∧ b*central N < (widthAtMost σ π r:ℝ)

theorem largest_bound {σ π : Pattern} {e : ℝ}
    (h : ∀ i, ((level (interval σ π) i).card:ℝ) < e) :
    (largest σ π:ℝ) < e := by
  obtain ⟨i,_,g⟩ := exists_mem_eq_sup (range (π.len+1)) (nonempty_range_iff.mpr (by omega))
    (fun j => (level (interval σ π) j).card)
  rw [largest,g]
  exact h i

theorem Meets.gain {N r : ℕ} {b Λ : ℝ} (h : Meets N r b Λ) :
    ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧
      b-Λ < ((widthAtMost σ π r:ℝ)-largest σ π)/central N := by
  obtain ⟨σ,π,e,t,v,u⟩ := h
  refine ⟨σ,π,e,t,(lt_div_iff₀ (central_pos N)).mpr ?_⟩
  linarith

theorem paid_window {N s L D : ℕ} {a : Word l} {J : Finset ℕ} {q R δ ε : ℝ}
    (h : 0 < N) (p : 0 ≤ R) (d : 0 < δ) (r : 0 < q)
    (u : R + variance N s/ε^2 + stripRate N L D ≤ δ*q)
    (b : q*2^N ≤ binMass N a J) :
    0 < binMass N a J ∧ transferCost N l s L D R ε ≤ δ * binMass N a J := by
  refine ⟨lt_of_lt_of_le (by positivity) b,(transfer_rate h p).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right u (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b d.le)

end
end Patterns.Array
