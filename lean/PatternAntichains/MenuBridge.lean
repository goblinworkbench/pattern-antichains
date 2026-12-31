import PatternAntichains.Residual
import PatternAntichains.LengthTransfer

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open Trial Matching Moment Sites

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (W : Circuit C V D l) (g : Graph C V)

open Reserve
open Real (sqrt exp)

def gridExpense (C V : Type) [Fintype C] [Fintype V] (l D L : ℕ) :=
  reserveCost (l+Fintype.card (C × V)) (Fintype.card (C × V)) l D L

theorem Circuit.pad {N}
    (room : 2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N) :
    ∃ π, Nonempty (Padding D (top (W.grid g).M) π) ∧ π.len = N := by
  apply (W.grid g).pad
  have e : (W.grid g).G.card * (W.grid g).D^2 = Trial.volume C V D := by
    change (W.G g).card*D^2 = _
    rw [W.edges_card,Trial.volume]
  rw [e]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (W.grid g).overhead_le _)) _).trans room

theorem Circuit.individual {t : Word l → ℝ} {γ r : ℝ}
    (h : (∑ a, (W.trial a).tails g (t a) γ) < r) (a) :
    (W.trial a).tails g (t a) γ ≤ r := by
  refine (single_le_sum (f := fun i => (W.trial i).tails g (t i) γ)
    ?_ (mem_univ a)).trans h.le
  intro i _
  change 0 ≤ (W.trial i).tails g (t i) γ
  rw [Model.tail_count]
  positivity

def menuTotal (N : ℕ) (F : Finset (Word l)) (k : Word l → ℕ) :=
  ∑ a ∈ F, ((N-l).choose (k a-a.card) : ℝ)

/-- Payoff at the requested lengths. The only counting hypotheses left
are numerical inequalities on binomial sums over comparison windows. -/
theorem Circuit.lower {N r} {γ ε δ R : ℝ} {v : Word l → ℝ}
    (e : 0 < ε) (tails : (∑ a, (W.trial a).tails g (v a) γ) < R)
    (room : 2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N)
    (F : Finset (Word l)) (k : Word l → ℕ) (t : Word l → ℝ) (ht : Antitone t)
    (sep : ∀ a ∈ F, ∀ b ∈ F, k a < k b → t a < t b)
    (few : (F.image k).card ≤ r) (feasible : ∀ a ∈ F, a.card ≤ k a)
    (windows : ∀ a ∈ F, ∃ J : Finset ℕ,
      (∀ i ∈ J, a.card ≤ i ∧ i ≤ k a) ∧ (∀ i ∈ J, v a + γ + ε ≤ score N i) ∧
      0 < binMass N a J ∧
      transferCost N l (Trial.volume C V D) W.L D R ε ≤ δ * binMass N a J) :
    ∃ π : Pattern, π.len = N ∧ (W.grid g).bottom ≤ π ∧
      (1-δ)*menuTotal N F k ≤
        (widthAtMost (W.grid g).bottom π r:ℝ) + stripLoss N W.L D := by
  obtain ⟨π,⟨p⟩,len⟩ := W.pad g room
  subst N
  refine ⟨π,rfl,?_,?_⟩
  · obtain ⟨U,h⟩ := p.extend W.big univ
    exact (((W.grid g).encoding p h (strips_full
      (show 0 < W.L/2 by have := W.wide; omega))).mpr
      (W.grid g).success_full).trans (pattern_le _ _)
  apply (W.grid g).payoff p F k t ht sep few feasible
  intro a ha
  obtain ⟨J,u,y,z,b⟩ := windows a ha
  refine W.high_layer g p e u y z (le_trans ?_ b)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (W.individual g tails a) (by positivity)) le_rfl) le_rfl

/-- End-to-end finite bridge using the uniform threshold estimate. The
input has no graph, mark set, source, chain or qualifying family. -/
theorem menu_bridge {c γ ζ : ℝ} {U T : Set ℝ} (hc : 0 < c)
    (hu : IsCompact U) (hp : U ⊆ Set.Ioi 0) (hx : IsCompact T) (hz : 0 < ζ) :
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
      {D l κ N r} (W : Circuit C V D l), Tuned W c κ → k₀ ≤ κ → W.alpha ∈ U →
      ∀ v : Word l → ℝ, (∀ a, v a ∈ T) →
      (∀ a, |W.mass a - exp (W.alpha/2-sqrt W.alpha*v a)| < η) →
      2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N →
      ∀ (F : Finset (Word l)) (k : Word l → ℕ) (t : Word l → ℝ) (ε δ : ℝ), 0 < ε →
      Antitone t → (∀ a ∈ F, ∀ b ∈ F, k a < k b → t a < t b) →
      (F.image k).card ≤ r → (∀ a ∈ F, a.card ≤ k a) →
      (∀ a ∈ F, ∃ J : Finset ℕ,
        (∀ i ∈ J, a.card ≤ i ∧ i ≤ k a) ∧ (∀ i ∈ J, v a + γ + ε ≤ score N i) ∧
        0 < binMass N a J ∧ transferCost N l (Trial.volume C V D) W.L D
          (2^l*(2*exp (-sqrt W.alpha*γ)+ζ)) ε ≤ δ * binMass N a J) →
      ∃ σ π : Pattern, π.len = N ∧ σ ≤ π ∧
        (1-δ)*menuTotal N F k ≤ (widthAtMost σ π r:ℝ) + stripLoss N W.L D := by
  obtain ⟨k₀,η,p,h⟩ := one_graph (γ := γ) hc hu hp hx hz
  refine ⟨k₀,η,p,?_⟩
  intro C V fc fv dc dv D l κ N r W u grow a v b m room F k t ε δ e ht sep few feasible windows
  obtain ⟨g,_,tails⟩ := h W u grow a v b m
  exact ⟨_,W.lower g e tails room F k t ht sep few feasible windows⟩

end
end Patterns.Array
