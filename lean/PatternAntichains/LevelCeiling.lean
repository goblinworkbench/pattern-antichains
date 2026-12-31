import PatternAntichains.ProfileBridge

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Reserve Matching Moment Sites Trial

variable {π : Pattern} (p : Padding B.D (top B.M) π)

theorem Blueprint.level_bound (k : ℕ) :
    (level (interval B.bottom π) k).card ≤
      ∑ a : Word l, ((slice (B.keys p) a k).filter fun U => B.bottom ≤ pattern π U).card := by
  rw [← B.chosen_card p univ (fun _ => k)]
  refine le_trans (card_le_card ?_) (card_image_le (f := pattern π))
  intro β h
  obtain ⟨e,t⟩ := mem_filter.mp h
  obtain ⟨U,v,rfl⟩ := mem_image.mp (image_layer.mpr ⟨(mem_interval.mp e).2,t⟩)
  exact mem_image.mpr ⟨U,(B.chosen_mem p _ _ _).mpr
    ⟨mem_univ _,mem_layer.mp v,(mem_interval.mp e).1⟩,rfl⟩

def ceiling (N : ℕ) (x : Word l → ℕ) (δ : ℝ) (k : ℕ) :=
  ∑ a : Word l, (if k ≤ x a then δ else 1) * bin (N-l) (k-a.card)

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
variable (p' : Padding D (top (W.grid g).M) π)

include p' in
theorem Circuit.ceiling {x : Word l → ℕ} {δ γ ε R : ℝ} {v : Word l → ℝ}
    (e : 0 < ε) (d : 0 < δ) (tails : (∑ a, (W.trial a).tails g (v a) γ) < R)
    (windows : ∀ a, ∃ J : Finset ℕ, (∀ i ∈ J, x a ≤ i) ∧
      (∀ i ∈ J, score π.len i ≤ v a-γ-ε) ∧ 0 < binMass π.len a J ∧
      transferCost π.len l (Trial.volume C V D) W.L D R ε ≤ δ * binMass π.len a J)
    (k : ℕ) :
    ((level (interval (W.grid g).bottom π) k).card : ℝ) ≤ Array.ceiling π.len x δ k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr ((W.grid g).level_bound p' k)
  rw [Nat.cast_sum] at h
  apply h.trans
  apply sum_le_sum
  intro a _
  have inj := W.key_inj g p'
  by_cases b : a.card ≤ k
  · unfold bin
    have mass := slice_size _ a inj b
    rw [Fintype.card_fin] at mass
    rw [← mass]
    split
    · rename_i j
      obtain ⟨J,r,s,pos,c⟩ := windows a
      refine W.low_layer g p' e b (fun i hi => j.trans (r i hi)) s pos (le_trans ?_ c)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (W.individual g tails a) (by positivity)) le_rfl) le_rfl
    rw [one_mul]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have z : slice ((W.grid g).keys p') a k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U h
    obtain ⟨r,y⟩ := (mem_slice _ _ _ _).mp h
    apply b
    rw [← r,← y,← seen_count inj]
    exact card_le_card inter_subset_right
  rw [z,filter_empty,card_empty,Nat.cast_zero]
  unfold bin
  split <;> positivity


theorem Circuit.two_sided {N r} {γ ε δ R : ℝ} {v : Word l → ℝ}
    (e : 0 < ε) (d : 0 < δ) (tails : (∑ a, (W.trial a).tails g (v a) γ) < R)
    (room : 2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N)
    (F : Finset (Word l)) (k x : Word l → ℕ) (t : Word l → ℝ) (ht : Antitone t)
    (sep : ∀ a ∈ F, ∀ b ∈ F, k a < k b → t a < t b)
    (few : (F.image k).card ≤ r) (feasible : ∀ a ∈ F, a.card ≤ k a)
    (high : ∀ a ∈ F, ∃ J : Finset ℕ,
      (∀ i ∈ J, a.card ≤ i ∧ i ≤ k a) ∧ (∀ i ∈ J, v a + γ + ε ≤ score N i) ∧
      0 < binMass N a J ∧ transferCost N l (Trial.volume C V D) W.L D R ε ≤ δ * binMass N a J)
    (low : ∀ a, ∃ J : Finset ℕ, (∀ i ∈ J, x a ≤ i) ∧
      (∀ i ∈ J, score N i ≤ v a-γ-ε) ∧ 0 < binMass N a J ∧
      transferCost N l (Trial.volume C V D) W.L D R ε ≤ δ * binMass N a J) :
    ∃ π : Pattern, π.len = N ∧ (W.grid g).bottom ≤ π ∧
      (∀ i, ((level (interval (W.grid g).bottom π) i).card:ℝ) ≤ Array.ceiling N x δ i) ∧
      (1-δ)*menuTotal N F k ≤
        (widthAtMost (W.grid g).bottom π r:ℝ) + stripLoss N W.L D := by
  obtain ⟨π,⟨p⟩,len⟩ := W.pad g room
  subst N
  refine ⟨π,rfl,?_,W.ceiling g p e d tails low,?_⟩
  · obtain ⟨U,h⟩ := p.extend W.big univ
    exact (((W.grid g).encoding p h (strips_full
      (show 0 < W.L/2 by have := W.wide; omega))).mpr
      (W.grid g).success_full).trans (pattern_le _ _)
  apply (W.grid g).payoff p F k t ht sep few feasible
  intro a ha
  obtain ⟨J,u,y,z,b⟩ := high a ha
  refine W.high_layer g p e u y z (le_trans ?_ b)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (W.individual g tails a) (by positivity)) le_rfl) le_rfl

end
end Patterns.Array
