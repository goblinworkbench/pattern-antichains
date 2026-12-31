import PatternAntichains.Likelihood

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {D d : ℕ}
variable (K : Model I D d) (E : Finset (I × I))

def Model.fair : Model I D d := { K with p := 1/2, pos := by norm_num, lt := by norm_num }

def Model.Z := number (assignments I D) (canon K.tables E)

/-- Error outside the ambiguity window [r,1/r] of the exact
likelihood-ratio prediction. Z is integer valued even for sparse pools. -/
def Model.wrong (m r : ℝ) (t : Table I I) :=
  let a := m * phi K.p (space E D).card t.card
  (K.Z E t = 0 ∧ 1 ≤ r*a) ∨ (0 < K.Z E t ∧ a ≤ r)

def Model.risk (m r : ℝ) :=
  ∑ t ∈ (space E D).powerset with K.wrong E m r t, siteWeight (space E D) (1/2) t

def Model.centered (m : ℝ) :=
  ∑ t ∈ (space E D).powerset, siteWeight (space E D) K.p t *
    (K.Z E t - m*phi K.p (space E D).card t.card)^2

theorem Model.Z_gap (t) : K.Z E t = 0 ∨ 1 ≤ K.Z E t := by
  unfold Z number
  norm_cast
  omega

theorem Model.risk_count (m r) :
    K.risk E m r = (((space E D).powerset.filter (K.wrong E m r)).card : ℝ) *
      (1/2:ℝ)^(space E D).card := by
  unfold risk siteWeight
  refine (sum_congr rfl (g := fun _ => (1/2:ℝ)^(space E D).card)
    (fun t ht => fair_coin (mem_powerset.mp (mem_filter.mp ht).1))).trans ?_
  rw [sum_const,nsmul_eq_mul]

theorem Model.centered_eq (m : ℝ) :
    K.centered E m = K.moment E 2 - 2*m*K.fair.moment E 1 +
      m^2 * inflation K.p (space E D).card := by
  rw [← square_phi K.pos K.lt,Model.moment,Model.moment,
    Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  change mass (space E D) (fun _ => K.p) t * (K.Z E t - _)^2 =
    mass _ _ _ * (K.Z E t)^2 - 2*m*(mass (space E D) (fun _ => (1/2:ℝ)) t *
      (K.Z E t)^1) + _
  rw [← change_coin K.pos K.lt (mem_powerset.mp ht)]
  ring

theorem Model.tail_cost {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    m*K.risk E m r ≤ r*(K.centered E m + K.moment E 1) := by
  rw [risk,sum_filter,centered,moment,← sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  have hw := mass_nonneg (p := fun _ => K.p) (fun _ _ => ⟨K.pos.le,K.lt.le⟩) ht
  have hz := K.Z_gap E t
  have hp : 0 ≤ K.Z E t := by rcases hz with h|h <;> linarith
  simp only [siteWeight,pow_one,Model.Z]
  rw [← mul_add]
  split
  · rename_i e
    rw [← change_coin K.pos K.lt (mem_powerset.mp ht)]
    have u := wrong_charge hm (phi_pos K.pos K.lt (space E D).card t.card) hr hz e
    unfold Model.Z at u
    convert mul_le_mul_of_nonneg_left u hw using 1 <;> ring
  rw [mul_zero]
  exact mul_nonneg hr (mul_nonneg hw (add_nonneg (sq_nonneg _) hp))

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (A : Experiment C V D)

def volume (C V : Type) [Fintype C] [Fintype V] (D : ℕ) :=
  Fintype.card C * Fintype.card (C × V) * D^2

theorem uniform_sites (g : Graph C V) :
    (space (edgeSet g) D).card = volume C V D := by
  rw [space_card,card_edgeSet,volume]

def Model.meanRisk (m r : ℝ) :=
  ∑ g : Graph C V, prob g * A.risk (edgeSet g) m r

theorem Model.transfer {m r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    m*A.meanRisk m r ≤ r*(A.average 2 - 2*m*A.fair.average 1 +
      m^2*inflation A.p (volume C V D) + A.average 1) := by
  let c := m^2*inflation A.p (volume C V D)
  have eq : c = ∑ g : Graph C V, prob g * c := by
    rw [← sum_mul,prob_sum,one_mul]
  change _ ≤ r*(A.average 2 - 2*m*A.fair.average 1 + c + A.average 1)
  rw [eq,meanRisk,average,average,average,Finset.mul_sum,Finset.mul_sum,
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro g _
  have k := A.tail_cost (edgeSet g) hm hr
  rw [A.centered_eq,uniform_sites] at k
  unfold c
  convert mul_le_mul_of_nonneg_left k (prob_nonneg g) using 1 <;> ring

end
end Patterns.Trial
