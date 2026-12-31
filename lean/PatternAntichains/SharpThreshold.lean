import PatternAntichains.OpenScore

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

open Filter Topology
open Real (sqrt)
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V)

/-- The union of both bad tails. The event is measured at fair density,
regardless of the bias used to prove the bound. -/
def Model.mistake (t γ : ℝ) (T : Table (C × V) (C × V)) :=
  let V' := score (volume C V D) T.card
  let Z := A.Z (edgeSet g) T
  (0 < Z ∧ V' ≤ t-γ) ∨ (¬0 < Z ∧ t+γ ≤ V')

def Model.tails (t γ : ℝ) :=
  ∑ T ∈ (space (edgeSet g) D).powerset with A.mistake g t γ T,
    siteWeight (space (edgeSet g) D) (1/2) T

def Model.errors (t γ : ℝ) := ∑ g : Graph C V, prob g * A.tails g t γ

theorem Model.mistake_iff (t γ T) :
    A.mistake g t γ T ↔
      ((∃ x y, (A.openTable g T).Solves x y) ∧ score (volume C V D) T.card ≤ t-γ) ∨
      (¬(∃ x y, (A.openTable g T).Solves x y) ∧ t+γ ≤ score (volume C V D) T.card) := by
  simp only [mistake,Z,A.positive_iff]

theorem Model.tail_count (t γ) :
    A.tails g t γ = (((space (edgeSet g) D).powerset.filter (A.mistake g t γ)).card : ℝ) *
      (1/2:ℝ)^(volume C V D) := by
  unfold tails siteWeight
  rw [← uniform_sites g]
  refine (sum_congr rfl (g := fun _ => (1/2:ℝ)^(space (edgeSet g) D).card)
    (fun T h => fair_coin (mem_powerset.mp (mem_filter.mp h).1))).trans ?_
  rw [sum_const,nsmul_eq_mul]

variable {c K a : ℝ} (w : Paper c K)

theorem Paper.tails_le {t γ r : ℝ} (e : w.shifted) (hr : 0 ≤ r) (p : 0 ≤ w.gradient)
    (lo : w.signal (t-γ) ≤ r) (hi : 1 ≤ r*w.signal (t+γ)) :
    w.A.errors t γ ≤ w.A.meanRisk w.M r := by
  apply sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg g)
  rw [Model.tail_count,Model.risk_count,uniform_sites]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T h
  obtain ⟨ht,z⟩ := mem_filter.mp h
  have s := card_le_card (mem_powerset.mp ht)
  rw [uniform_sites] at s
  apply mem_filter.mpr
  refine ⟨ht,?_⟩
  simp only [Model.wrong,uniform_sites,← w.signal_eq e s]
  rcases z with ⟨sol,v⟩|⟨sol,v⟩
  · exact .inr ⟨sol,(w.signal_mono p v).trans lo⟩
  have z0 := (w.A.Z_gap (edgeSet g) T).resolve_right (fun f => sol (zero_lt_one.trans_le f))
  exact .inl ⟨z0,hi.trans (mul_le_mul_of_nonneg_left (w.signal_mono p v) hr)⟩

/-- Sequential version of §7, for the actual graph and site experiment.
The hypothesis is the label tuning at fair density. Both tails together
have asymptotic upper bound 2 exp(-√a γ). -/
theorem Reg.sharp_threshold {s : ℕ → Paper c K} (l : Reg s a)
    {u : ℕ → ℝ} {t γ R : ℝ} (e : ∀ n, (s n).shifted)
    (f : Tendsto (fun n => (s n).fair.M) atTop (𝓝 (exp (a/2-sqrt a*t))))
    (ut : Tendsto u atTop (𝓝 t)) (hR : 2*exp (-sqrt a*γ) < R) :
    ∀ᶠ n in atTop, (s n).A.errors (u n) γ < R := by
  obtain ⟨r,hr,k⟩ := exists_between (show exp (-sqrt a*γ) < R/2 by linarith)
  have rp := (Real.exp_pos _).trans hr
  have x := l.signal_limit e f (ut.sub_const γ)
  have y := (l.signal_limit e f (ut.add_const γ)).const_mul r
  rw [show sqrt a*(t-γ-t) = -sqrt a*γ by ring] at x
  have m : 1 < r*exp (sqrt a*(t+γ-t)) := by
    have z := mul_lt_mul_of_pos_right hr (Real.exp_pos (sqrt a*(t+γ-t)))
    rwa [← Real.exp_add,show -sqrt a*γ+sqrt a*(t+γ-t) = 0 by ring,Real.exp_zero] at z
  filter_upwards [l.risk_small e rp.le (show 2*r < R by linarith) (Real.exp_pos _) f,
    l.gradient.eventually_const_lt (Real.sqrt_pos.mpr l.ha),
    x.eventually_lt_const hr,y.eventually_const_lt m] with n h p lo hi
  exact ((s n).tails_le (e n) rp.le p.le lo.le hi.le).trans_lt h

end
end Patterns.Trial
