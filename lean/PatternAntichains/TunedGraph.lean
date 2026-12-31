import PatternAntichains.SharedGraph
import PatternAntichains.UniformThreshold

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

open Real (sqrt exp)

/-- Arithmetic and label hypotheses only. The graph and all coordinates
are chosen after the pools, hub partition and order have been fixed. -/
structure Tuned (W : Circuit C V D l) (c : ℝ) (k : ℕ) : Prop where
  size : D = 2^k+1
  degree : Fintype.card C = 2*k
  bias : 2*W.A.p = 1-1/(D:ℝ)^2
  left : ∀ i, D ≤ (W.A.left.labels i).card+1
  right : ∀ j, j ≠ W.hub → D ≤ (W.A.right.labels j).card+1
  classes : c*D ≤ ((W.pool ∅).labels W.hub).card

variable {W} {c : ℝ} {k : ℕ} (h : Tuned W c k)

theorem Circuit.available_mono {A A' : Word l} (sub : A ⊆ A') (i) :
    (W.pool A).labels i ⊆ (W.pool A').labels i := by
  intro b hb
  obtain ⟨v,u⟩ := (W.pool_mem A i b).mp hb
  exact (W.pool_mem A' i b).mpr ⟨v,fun e => (u e).trans sub⟩

include h in
theorem Tuned.window : (D:ℝ)^2 * |W.A.p-1/2| ≤ 1 := by
  have p : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by have := W.big; omega)
  have e : W.A.p-1/2 = -(1/(D:ℝ)^2)/2 := by linarith [h.bias]
  have f : 0 < 1/(D:ℝ)^2 := by positivity
  rw [e,abs_of_nonpos (by linarith)]
  field_simp
  norm_num

def Tuned.paper (A : Word l) : Paper c 1 where
  C := C
  V := V
  nv := ⟨W.hub.2⟩
  D := D
  k := k
  size := h.size
  degree := h.degree
  A := W.trial A
  window := h.window
  hub := W.hub
  left := h.left
  right j v := by
    change D ≤ ((W.pool A).labels j).card + 1
    simp only [Circuit.pool,if_neg v]
    exact h.right j v
  special := h.classes.trans (Nat.cast_le.mpr (card_le_card
    (W.available_mono (empty_subset A) W.hub)))

def Circuit.alpha (_ : Circuit C V D l) := (Fintype.card (C × V) : ℝ)*Fintype.card C/(D:ℝ)^2
def Circuit.mass (W : Circuit C V D l) (a : Word l) :=
  (W.trial a).fair.correctedMass (3*W.alpha/8)

/-- The threshold bound selects one graph simultaneously for every word.
D, the class types, label sets and order may vary above the common cutoff. -/
theorem one_graph {U T : Set ℝ} {γ δ : ℝ} (hc : 0 < c)
    (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0) (ht : IsCompact T) (hd : 0 < δ) :
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
      {D l k} (W : Circuit C V D l), Tuned W c k → k₀ ≤ k → W.alpha ∈ U →
      ∀ t : Word l → ℝ, (∀ a, t a ∈ T) →
      (∀ a, |W.mass a - exp (W.alpha/2-sqrt W.alpha*t a)| < η) →
      ∃ g, (W.grid g).limit ≤ l+Fintype.card (C × V)+Fintype.card (C × V) ∧
        (∑ a, (W.trial a).tails g (t a) γ) < 2^l*(2*exp (-sqrt W.alpha*γ)+δ) := by
  obtain ⟨k₀,η,p,f⟩ := uniform_threshold (K := 1) (γ := γ) hc hu hp ht hd
  refine ⟨k₀,η,p,?_⟩
  intro C V fc fv dc dv D l k W h u a t r z
  apply W.common
  exact fun i => f (h.paper i) (t i) u a (r i) h.bias (z i)

end
end Patterns.Array
