import PatternAntichains.TotalScore

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def binMass (N : ℕ) (A : Word l) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, ((N-l).choose (i-A.card) : ℝ)

theorem window_mass {N} {f : Fin l → Fin N} (h : Function.Injective f)
    {A : Word l} {J} (v : ∀ i ∈ J, A.card ≤ i) :
    ((window f A J).card : ℝ) = binMass N A J := by
  rw [window_size,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [slice_size f A h (v i hi),Fintype.card_fin]

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)

open Reserve
variable {π : Pattern} (p : Padding D (top (W.grid g).M) π)

def transferCost (N l n L D : ℕ) (r ε : ℝ) :=
  (2:ℝ)^(N-l)*r + noiseLoss N n ε + stripLoss N L D

def Circuit.occurs (_p : Padding D (top (W.grid g).M) π) (U : Positions π) := (W.grid g).bottom ≤ pattern π U

theorem Circuit.up : Monotone (W.occurs g p) := by
  intro S T h k
  exact (show (W.grid g).bottom ≤ pattern π S from k).trans (pattern_mono h)

variable {A : Word l} {J : Finset ℕ} {k : ℕ} {t γ ε δ : ℝ}

theorem Circuit.high_layer (e : 0 < ε) (v : ∀ i ∈ J, A.card ≤ i ∧ i ≤ k)
    (sep : ∀ i ∈ J, t+γ+ε ≤ score π.len i)
    (pos : 0 < binMass π.len A J)
    (h : transferCost π.len l (Trial.volume C V D) W.L D ((W.trial A).tails g t γ) ε ≤
      δ * binMass π.len A J) :
    (badAt ((W.grid g).keys p) A (W.occurs g p) k:ℝ) ≤
      δ * (slice ((W.grid g).keys p) A k).card := by
  have a := W.key_inj g p
  have z := window_mass (A := A) (J := J) a (fun i hi => (v i hi).1)
  rw [← z] at pos h
  refine upper_fraction (high_length _ _ _ _ a (W.up g p) v) (Nat.cast_pos.mp pos) ?_
  refine le_trans (b := ((W.exceptions g p A t γ ε).card:ℝ)) ?_
    ((W.exception_cost g p A t γ e).trans h)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro U hu
  obtain ⟨u,d⟩ := mem_filter.mp hu
  obtain ⟨b,i⟩ := (mem_window _ _ _ _).mp u
  by_contra out
  exact d ((W.outside g p b out).2 (sep U.card i))

theorem Circuit.low_layer (e : 0 < ε) (a : A.card ≤ k) (v : ∀ i ∈ J, k ≤ i)
    (sep : ∀ i ∈ J, score π.len i ≤ t-γ-ε)
    (pos : 0 < binMass π.len A J)
    (h : transferCost π.len l (Trial.volume C V D) W.L D ((W.trial A).tails g t γ) ε ≤
      δ * binMass π.len A J) :
    (((slice ((W.grid g).keys p) A k).filter (W.occurs g p)).card:ℝ) ≤
      δ * (slice ((W.grid g).keys p) A k).card := by
  have j := W.key_inj g p
  have z := window_mass (A := A) (J := J) j (fun i hi => a.trans (v i hi))
  rw [← z] at pos h
  refine upper_fraction (low_length _ _ _ _ j (W.up g p) a v) (Nat.cast_pos.mp pos) ?_
  refine le_trans (b := ((W.exceptions g p A t γ ε).card:ℝ)) ?_
    ((W.exception_cost g p A t γ e).trans h)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro U hu
  obtain ⟨u,d⟩ := mem_filter.mp hu
  obtain ⟨b,i⟩ := (mem_window _ _ _ _).mp u
  by_contra out
  exact (W.outside g p b out).1 (sep U.card i) d

end
end Patterns.Array
