import PatternAntichains.Targets
import PatternAntichains.PoolBoard

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (P : Board C V n)

def Board.drift (P : Board C V n) := 3*P.a/8

/-- Numerical conditions guaranteeing one labelling for the whole menu. -/
structure InRange (P : Board C V n) (t : Word l → ℝ) (c η : ℝ) : Prop where
  pos : 0 < P.a
  low : exp (-P.drift)/(1+P.slots*(1/(n:ℝ)/8)) ≤ bundle P.a t univ
  high : bundle P.a t univ ≤ (1+P.slots*(1/(n:ℝ)/4))*exp (-P.drift)
  share : c*((n:ℝ)+1)+1 ≤ ((n:ℝ)+1) * bundle P.a t ∅ / bundle P.a t univ
  mesh : bundle P.a t univ * ((2^l+7)*(1/(n:ℝ))) < η

variable {t : Word l → ℝ} {c η : ℝ}

theorem split_labels {α : ℝ} (D : ℕ)
    (p : c*D+1 ≤ D*bundle α t ∅/bundle α t univ) :
    ∃ f : Fin D → Word l, c*D ≤ ((univ.filter fun i => f i = ∅).card:ℝ) ∧
      ∀ A : Word l, |((univ.filter fun i => f i ∈ A.powerset).card:ℝ) -
        D*bundle α t A/bundle α t univ| ≤ (2:ℝ)^l := by
  have r := bundle_pos (α := α) (t := t) univ
  rw [bundle_sum] at r
  obtain ⟨f,a⟩ := weighted_classes (priceTag α t) (fun _ => (Real.exp_pos _).le) r D
  have e (A : Word l) : |((univ.filter fun i => f i ∈ A.powerset).card:ℝ) -
      D*bundle α t A/bundle α t univ| ≤ A.powerset.card := by
    rw [bundle_sum]
    exact a A.powerset
  refine ⟨f,?_,fun A => (e A).trans (powerset_card A)⟩
  have b := (abs_le.mp (e ∅)).1
  rw [powerset_empty,card_singleton,Nat.cast_one] at b
  simp only [mem_singleton] at b
  linarith

theorem Board.choose_labels (h : InRange P t c η) (u : 0 < c) :
    ∃ W : Circuit C V (n+1) l, W.L = P.L ∧ W.alpha = P.a ∧ Tuned W c P.k ∧
    ∀ A, |W.mass A - exp (P.a/2-sqrt P.a*target P.a t A)| < η := by
  have y : 2 ≤ n := by have := P.big; omega
  have p := bundle_pos (α := P.a) (t := t) univ
  obtain ⟨a,b⟩ := bulk_ends y P.slots P.drift
  obtain ⟨j,k,g,r⟩ := tune_bulk y p (a.trans h.low) (h.high.trans b)
  obtain ⟨s,t',v,e⟩ := ordinary_split P.hub k
  obtain ⟨f,free,shares⟩ := split_labels (α := P.a) (t := t) (c := c) (n+1) (by
    push_cast
    exact h.share)
  have exists_free : ∃ i, f i = ∅ := by
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < c*↑(n+1)).trans_le free))
    exact ⟨i,(mem_filter.mp hi).2⟩
  refine ⟨P.circuit s t' f exists_free,rfl,P.alpha,P.tuned (by simpa using free),fun A => ?_⟩
  rw [target_eq h.pos,P.mass v,e]
  have w := (bundle_pos (α := P.a) (t := t) A).le
  have z := bundle_top (α := P.a) (t := t) A
  have q := shares A
  rw [Nat.cast_add,Nat.cast_one,mul_div_assoc] at q
  have m := (card_le_univ (univ.filter fun i => f i ∈ A.powerset)).trans_eq (Fintype.card_fin _)
  have d := factor_share y m (div_nonneg w p.le) ((div_le_one p).mpr z) q
  have pos := P.pos
  exact (multiplied_share p g r (by positivity) w z d).trans_lt h.mesh

end
end Patterns.Array
