import PatternAntichains.Conditioned
import PatternAntichains.CoinNoise
import PatternAntichains.GroupBound

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

theorem seen_count {I : Type} [Fintype I] {N} {f : I → Fin N}
    (inj : Function.Injective f) (U : Finset (Fin N)) :
    (univ.image f ∩ U).card = (seen f U).card := by
  have e : univ.image f ∩ U = (seen f U).image f := by
    ext i
    simp only [mem_inter,mem_image,mem_univ,true_and,seen_mem]
    constructor
    · rintro ⟨⟨j,rfl⟩,h⟩
      exact ⟨j,h,rfl⟩
    rintro ⟨j,h,rfl⟩
    exact ⟨⟨j,rfl⟩,h⟩
  rw [e,card_image_of_injective _ inj]

def stripLoss (N w D : ℕ) : ℝ := 2*N*2^N/2^min (w/2) (D/20)
def noiseLoss (N d : ℕ) (ε : ℝ) := (2:ℝ)^N * variance N d / ε^2

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)
local notation "I" => C × V
local notation "d" => Fintype.card (C × V)

open Reserve
variable {π : Pattern} (p : Padding D (top (W.grid g).M) π)

def Circuit.sites := univ.image ((W.grid g).inputs p)

theorem Circuit.inputs_inj : Function.Injective ((W.grid g).inputs p) :=
  p.matches.1.injective.comp (W.grid g).dot_inj

theorem Circuit.sites_size : (W.sites g p).card = Trial.volume C V D := by
  rw [sites,card_image_of_injective _ (W.inputs_inj g p),← uniform_sites g,
    ← W.wire_range,card_image_of_injective _ (W.wire_inj g)]

theorem Circuit.diff (U : Positions π) :
    deviation (W.sites g p) U = score π.len U.card -
      score (Trial.volume C V D) (W.opened g p U).card := by
  rw [deviation,W.sites_size,W.open_count,sites,seen_count (W.inputs_inj g p)]

def Circuit.exceptions (A : Word l) (t γ ε : ℝ) :=
  ((W.cylinder g p A).filter fun U => (W.trial A).mistake g t γ (W.opened g p U)) ∪
  noisy (W.sites g p) ε ∪ misses (Clean p (W.L/2))

theorem Circuit.exception_cost (A : Word l) (t γ : ℝ) {ε} (e : 0 < ε) :
    ((W.exceptions g p A t γ ε).card:ℝ) ≤
      (2:ℝ)^(π.len-l)*(W.trial A).tails g t γ +
      noiseLoss π.len (Trial.volume C V D) ε + stripLoss π.len W.L D := by
  have vol : 0 < Trial.volume C V D := by
    have a := W.A.degree
    have c : 0 < D := by have := W.big; omega
    have v : 0 < Fintype.card (C × V) := Fintype.card_pos_iff.mpr ⟨W.hub⟩
    exact Nat.mul_pos (Nat.mul_pos a v) (pow_pos c _)
  have noise := noise_bound (X := W.sites g p) (by rwa [W.sites_size]) e
  rw [W.sites_size] at noise
  have strips : ((misses (Clean p (W.L/2))).card:ℝ) ≤ stripLoss π.len W.L D := by
    rw [stripLoss,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast bad_choices p W.big (show 0 < W.L/2 by have := W.wide; omega)
  let S := (W.cylinder g p A).filter fun U => (W.trial A).mistake g t γ (W.opened g p U)
  have h : (W.exceptions g p A t γ ε).card ≤ S.card + (noisy (W.sites g p) ε).card +
      (misses (Clean p (W.L/2))).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have k := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_add] at k
  have u : (S.card:ℝ) = 2^(π.len-l)*(W.trial A).tails g t γ := by
    unfold S
    rw [W.conditioned,W.cylinder_size]
    push_cast
    rfl
  exact k.trans (add_le_add (add_le_add u.le noise) strips)

theorem Circuit.outside {A t γ ε} {U : Positions π} (word : (W.grid g).wordOf p U = A)
    (out : U ∉ W.exceptions g p A t γ ε) :
    (score π.len U.card ≤ t-γ-ε → ¬(W.grid g).bottom ≤ pattern π U) ∧
    (t+γ+ε ≤ score π.len U.card → (W.grid g).bottom ≤ pattern π U) := by
  have clean : Clean p (W.L/2) U := by
    by_contra bad
    exact out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have diff : |deviation (W.sites g p) U| ≤ ε := le_of_not_gt (fun h =>
    out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))))
  rw [W.diff,abs_le] at diff
  have tail : ¬ (W.trial A).mistake g t γ (W.opened g p U) := fun h =>
    out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨(mem_fiber _ _ _).mpr word,h⟩)))
  rw [W.occurrence g p clean,word]
  constructor
  · intro v sol
    exact tail (.inl ⟨sol,by linarith only [diff,v]⟩)
  intro v
  by_contra fail
  exact tail (.inr ⟨fail,by linarith only [diff,v]⟩)

end
end Patterns.Array
