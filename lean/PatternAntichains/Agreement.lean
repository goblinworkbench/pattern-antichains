import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite independent trials, including the biased agreement law of §6.5.
All expectations here are finite weighted sums. -/
namespace Patterns.Agreement
open Finset
open Real (exp)
noncomputable section

variable {V A : Type*} [DecidableEq V]

/-- Weight of the exact set of successes among the trials in s. -/
def mass (s : Finset V) (p : V → ℝ) (t : Finset V) : ℝ :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)

variable {s : Finset V} {p : V → ℝ}

theorem mass_nonneg (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    {t : Finset V} (ht : t ∈ s.powerset) : 0 ≤ mass s p t :=
  mul_nonneg (prod_nonneg fun i hi => (hp i (mem_powerset.mp ht hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2)

theorem mass_sum (s : Finset V) (p : V → ℝ) : ∑ t ∈ s.powerset, mass s p t = 1 := by
  unfold mass
  rw [← prod_add p (fun i => 1 - p i) s]
  simp

/-- Identify the law of the success set of arbitrary, independent finite draws.
This applies just as well to draws of a pair of labels at each vertex. -/
theorem trial_law [Fintype V] [Fintype A] (w : V → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (hit : V → A → Prop) [∀ i, DecidablePred (hit i)]
    (p : V → ℝ) (hp : ∀ i, ∑ a with hit i a, w i a = p i) (t : Finset V) :
    (∑ x : V → A with (univ.filter fun i => hit i (x i)) = t, ∏ i, w i (x i)) =
      mass univ p t := by
  let f := fun i a => if (hit i a ↔ i ∈ t) then w i a else 0
  have marginal (i : V) : ∑ a, f i a = if i ∈ t then p i else 1 - p i := by
    by_cases hi : i ∈ t
    · simpa [f, hi, sum_filter] using hp i
    · have h := sum_filter_add_sum_filter_not univ (hit i) (w i)
      rw [hp i, hw i] at h
      simp only [f, hi, iff_false, if_false, ← sum_filter]
      linarith
  have joint (x : V → A) : (∏ i, f i (x i)) =
      if (univ.filter fun i => hit i (x i)) = t then ∏ i, w i (x i) else 0 := by
    split
    · next h =>
      apply prod_ite_of_true
      intro i _
      simpa using (show i ∈ univ.filter (fun j => hit j (x j)) ↔ i ∈ t by rw [h])
    · next h =>
      have bad : ∃ i, ¬ (hit i (x i) ↔ i ∈ t) := by
        by_contra! hall
        apply h
        ext i
        simpa using hall i
      obtain ⟨i, hi⟩ := bad
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [sum_filter]
  simp_rw [← joint]
  rw [← Fintype.prod_sum f]
  simp_rw [marginal]
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, univ_inter]
  rfl

/-- Step 0(ii). The labels at a vertex can have an arbitrary common law.
Unavailable labels may have weight zero. No uniformity is needed. -/
theorem collision_law [Fintype V] [Fintype A] [DecidableEq A]
    (w : V → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (t : Finset V) :
    (∑ x : V → A × A with (univ.filter fun i => (x i).1 = (x i).2) = t,
      ∏ i, w i (x i).1 * w i (x i).2) =
      mass univ (fun i => ∑ a, w i a ^ 2) t := by
  refine trial_law (A := A × A) (fun i a => w i a.1 * w i a.2) ?_ (fun _ a => a.1 = a.2)
    (fun i => ∑ a, w i a ^ 2) ?_ t
  · intro i
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, hw]
  · intro i
    rw [sum_filter, Fintype.sum_prod_type]
    simp [sq]

/-- Exact MGF of a sum of independent, possibly unequal Bernoulli trials. -/
theorem mgf_eq (s : Finset V) (p : V → ℝ) (x : ℝ) :
    (∑ t ∈ s.powerset, mass s p t * exp (t.card * x)) =
      ∏ i ∈ s, (p i * exp x + (1 - p i)) := by
  rw [prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, Real.exp_nat_mul, mass]
  ring

/-- A linear upper bound on the exponent on [0,3]. We allow the slightly
larger constant exp 3 in place of the paper's 8. -/
theorem exp_increment {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    exp x - 1 ≤ exp 3 * x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have k := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') hx
  linarith

def rate (s : Finset V) (p : V → ℝ) := exp 3 * ∑ i ∈ s, p i

omit [DecidableEq V] in
theorem rate_nonneg (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) : 0 ≤ rate s p :=
  mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i hi => (hp i hi).1)

/-- Step 3, one side of the graph. -/
theorem mgf_le (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    (∑ t ∈ s.powerset, mass s p t * exp (t.card * x)) ≤ exp (rate s p * x) := by
  rw [mgf_eq, rate, mul_sum, sum_mul, Real.exp_sum]
  apply prod_le_prod
  · intro i hi
    exact add_nonneg (mul_nonneg (hp i hi).1 (Real.exp_pos _).le) (sub_nonneg.mpr (hp i hi).2)
  intro i hi
  apply le_trans _ (Real.add_one_le_exp _)
  have h := mul_le_mul_of_nonneg_left (exp_increment hx hx') (hp i hi).1
  linarith

end
end Patterns.Agreement
