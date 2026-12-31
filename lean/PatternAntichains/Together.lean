import PatternAntichains.Requests

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites Reserve

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable {J : Type} {x : Word l → ℝ} {Λ : ℝ} {R : J → Request l}

def baseLine (x : Word l → ℝ) (d : ℝ) (a : Word l) := x a + 4*d
def topLine (x : Word l → ℝ) (d : ℝ) (a : Word l) := x a + 7*d

theorem Circuit.simultaneous {D N} (W : Circuit C V D l) (g : Graph C V)
    {d B : ℝ} {v : Word l → ℝ} (p : 0 < d) (ht : Antitone x)
    (good : ∀ j, (R j).legal x)
    (tails : (∑ a, (W.trial a).tails g (v a) d) < B)
    (room : 2*(Trial.volume C V D + gridExpense C V l D W.L)+D^2 ≤ 2*N)
    (levels : ∀ k, Array.ceiling N (fun a => cut N (x a)) d k < Λ*central N)
    (count : ∀ j, (R j).b * central N + stripLoss N W.L D <
        (1-d)*menuTotal N (R j).F (fun a => cut N ((R j).move d a)))
    (high : ∀ a, ∃ J : Finset ℕ,
      (∀ i ∈ J, a.card ≤ i ∧ i ≤ cut N (topLine x d a)) ∧ (∀ i ∈ J, v a+d+d ≤ score N i) ∧
      0 < binMass N a J ∧ transferCost N l (Trial.volume C V D) W.L D B d ≤ d * binMass N a J)
    (low : ∀ a, ∃ J : Finset ℕ, (∀ i ∈ J, cut N (x a) ≤ i) ∧
      (∀ i ∈ J, score N i ≤ v a-d-d) ∧ 0 < binMass N a J ∧
      transferCost N l (Trial.volume C V D) W.L D B d ≤ d * binMass N a J) :
    Joint N Λ R := by
  obtain ⟨π,⟨pad⟩,len⟩ := W.pad g room
  subst N
  refine ⟨(W.grid g).bottom,π,rfl,?_,largest_bound (fun i =>
    (W.ceiling g pad p p tails low i).trans_lt (levels i)),?_⟩
  · obtain ⟨U,h⟩ := pad.extend W.big univ
    exact (((W.grid g).encoding pad h (strips_full
      (show 0 < W.L/2 by have := W.wide; omega))).mpr
      (W.grid g).success_full).trans (pattern_le _ _)
  intro j
  obtain ⟨a,b,c,_⟩ := good j
  have s (i) (hi : i ∈ (R j).F) :
      cut π.len (topLine x d i) ≤ cut π.len ((R j).move d i) :=
    cut_mono _ (add_le_add (a i hi) le_rfl)
  refine lt_of_add_lt_add_right ((count j).trans_le ?_)
  apply (W.grid g).payoff pad (R j).F (fun i => cut π.len ((R j).move d i)) x ht
  · intro i hi k hk h
    apply b i hi k hk
    exact lt_of_not_ge fun e => h.not_ge (cut_mono _ (add_le_add e le_rfl))
  · exact ((R j).count d π.len).trans c
  · intro i hi
    obtain ⟨J,r,_,q,_⟩ := high i
    obtain ⟨k,kj⟩ := nonempty_of_ne_empty (show J ≠ ∅ by
      intro he
      simp [he,binMass] at q)
    exact (r k kj).1.trans ((r k kj).2.trans (s i hi))
  intro i hi
  obtain ⟨J,r,w,q,u⟩ := high i
  refine W.high_layer g pad p (fun k hk => ⟨(r k hk).1,(r k hk).2.trans (s i hi)⟩)
    w q (le_trans ?_ u)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (W.individual g tails i) (by positivity)) le_rfl) le_rfl

end
end Patterns.Array
