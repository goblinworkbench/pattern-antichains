import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform matching estimates for §6.1. The argument compares one marked
vertex with the average over all vertices by swapping two inputs. -/
namespace Patterns.Matching
open Finset
open Real (exp)
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator that the permutation sends every vertex of A into B. -/
def hit (A B : Finset V) (σ : Equiv.Perm V) : ℝ :=
  if ∀ i ∈ A, σ i ∈ B then 1 else 0

/-- For an unexposed i, forcing a hit at i costs at least as much as
forcing a hit at any j. Exposed j are already certain to hit. -/
theorem compare (A B : Finset V) {i : V} (hi : i ∉ A) (j : V) :
    (∑ σ, hit (insert i A) B σ) ≤ ∑ σ, hit (insert j A) B σ := by
  by_cases hj : j ∈ A
  · rw [insert_eq_of_mem hj]
    apply sum_le_sum
    intro σ _
    unfold hit
    split
    · next h =>
      rw [if_pos (fun a ha => h a (mem_insert_of_mem ha))]
    · split <;> norm_num
  · have hs : ∀ a ∈ A, Equiv.swap i j a = a :=
      fun a ha => Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ha hi)
        (ne_of_mem_of_not_mem ha hj)
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (hit (insert i A) B)]
    apply le_of_eq
    apply sum_congr rfl
    intro σ _
    change hit (insert i A) B (σ * Equiv.swap i j) = _
    have e : (∀ a ∈ A, σ (Equiv.swap i j a) ∈ B) ↔ (∀ a ∈ A, σ a ∈ B) := by
      exact forall_congr' fun a => forall_congr' fun ha => by rw [hs a ha]
    simp only [hit, forall_mem_insert, Equiv.Perm.mul_apply, Equiv.swap_apply_left, e]

theorem sum_insert (A B : Finset V) (σ : Equiv.Perm V) :
    ∑ j, hit (insert j A) B σ = B.card * hit A B σ := by
  by_cases h : ∀ a ∈ A, σ a ∈ B
  · simp only [hit, forall_mem_insert, eq_true h, and_true, if_true, mul_one]
    rw [Equiv.sum_comp σ (fun j => if j ∈ B then (1 : ℝ) else 0)]
    simp
  · simp [hit, h]

variable [Nonempty V]

/-- Sampling without replacement. No asymptotics or divisibility assumptions. -/
theorem all_hits (A B : Finset V) :
    (∑ σ, hit A B σ) ≤ (Fintype.card (Equiv.Perm V) : ℝ) *
      ((B.card : ℝ) / Fintype.card V)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hit]
  | @insert i A hi ih =>
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h := sum_le_sum (s := (univ : Finset V)) (fun j _ => compare A B hi j)
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at h
    simp_rw [sum_insert, ← mul_sum] at h
    apply le_of_mul_le_mul_left _ hn
    rw [card_insert_of_notMem hi, pow_succ]
    have k := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) B.card)
    apply (h.trans k).trans
    apply le_of_eq
    field_simp

/-- Number of matched edges with both ends marked. -/
def count (A B : Finset V) (σ : Equiv.Perm V) := (A.filter fun i => σ i ∈ B).card

omit [Nonempty V] in
theorem expand (A B : Finset V) (σ : Equiv.Perm V) (y : ℝ) :
    y ^ count A B σ = ∑ t ∈ A.powerset, (y - 1)^t.card * hit t B σ := by
  calc
    _ = ∏ i ∈ A, ((if σ i ∈ B then y - 1 else 0) + 1) := by
      rw [count, ← prod_const, prod_filter]
      apply prod_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [prod_add]
      apply sum_congr rfl
      intro t _
      rw [prod_ite_zero, prod_const, prod_const_one, mul_one, hit]
      split <;> simp

/-- The graph MGF for one uniform matching. -/
theorem mgf (A B : Finset V) {y : ℝ} (hy : 1 ≤ y) :
    (∑ σ, y ^ count A B σ) / Fintype.card (Equiv.Perm V) ≤
      (1 + (y - 1) * (B.card / (Fintype.card V : ℝ))) ^ A.card := by
  have hn : (0 : ℝ) < Fintype.card (Equiv.Perm V) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  simp_rw [expand]
  rw [sum_comm, ← prod_const, add_comm (1 : ℝ), prod_add, sum_mul]
  apply sum_le_sum
  intro t _
  rw [← mul_sum, prod_const, prod_const_one, mul_one, mul_pow]
  apply (mul_le_mul_of_nonneg_left (all_hits t B) (pow_nonneg (sub_nonneg.mpr hy) _)).trans
  exact le_of_eq (by ring)

theorem mgf_exp (A B : Finset V) {y : ℝ} (hy : 1 ≤ y) :
    (∑ σ, y ^ count A B σ) / Fintype.card (Equiv.Perm V) ≤
      exp ((y-1) / Fintype.card V * A.card * B.card) := by
  apply (mgf A B hy).trans
  have h := Real.add_one_le_exp ((y-1) * (B.card / (Fintype.card V : ℝ)))
  rw [add_comm] at h
  apply (pow_le_pow_left₀ (by have := sub_nonneg.mpr hy; positivity) h A.card).trans
  rw [← Real.exp_nat_mul]
  exact le_of_eq (by ring_nf)

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Independent uniform permutations, one per pair of classes. -/
abbrev Graph (C V : Type*) := C × C → Equiv.Perm V

def fiber (S : Finset (C × V)) (i : C) := univ.filter fun a => (i, a) ∈ S

omit [Nonempty V] in
theorem fiber_sum (S : Finset (C × V)) : (∑ i, (fiber S i).card) = S.card := by
  simp only [fiber, card_filter]
  rw [← Fintype.sum_prod_type' (fun i a => if (i, a) ∈ S then (1 : ℕ) else 0)]
  simp

def edges (S T : Finset (C × V)) (g : Graph C V) :=
  ∑ e : C × C, count (fiber S e.1) (fiber T e.2) (g e)

def prob (_ : Graph C V) : ℝ :=
  ∏ _ : C × C, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹

omit [Nonempty V] [DecidableEq C] in
theorem prob_nonneg (g : Graph C V) : 0 ≤ prob g :=
  prod_nonneg fun _ _ => by positivity

omit [Nonempty V] in
theorem prob_sum : ∑ g : Graph C V, prob g = 1 := by
  have nn : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by positivity
  rw [show prob = fun (_ : Graph C V) => ∏ _ : C × C,
      (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ from rfl,
    ← Fintype.prod_sum (fun (_ : C × C) (_ : Equiv.Perm V) =>
      (Fintype.card (Equiv.Perm V) : ℝ)⁻¹)]
  simp [nn]

/-- The exponential graph bound for fixed agreement sets. The class size
is h' = h/d, so the exponent is exactly (y−1)d |S| |T| / h. -/
theorem graph_mgf (S T : Finset (C × V)) {y : ℝ} (hy : 1 ≤ y) :
    (∑ g : Graph C V, prob g * y ^ edges S T g) ≤
      exp ((y-1) / Fintype.card V * S.card * T.card) := by
  let f (e : C × C) (σ : Equiv.Perm V) :=
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * y ^ count (fiber S e.1) (fiber T e.2) σ
  let t (e : C × C) := (y-1) / Fintype.card V * (fiber S e.1).card * (fiber T e.2).card
  have total : ∑ e, t e = (y-1) / Fintype.card V * S.card * T.card := by
    have hS : ∑ i, ((fiber S i).card : ℝ) = S.card := by rw [← Nat.cast_sum, fiber_sum]
    have hT : ∑ i, ((fiber T i).card : ℝ) = T.card := by rw [← Nat.cast_sum, fiber_sum]
    rw [Fintype.sum_prod_type]
    simp only [t, ← mul_sum, hT, ← sum_mul, hS]
  have expand (g : Graph C V) : prob g * y ^ edges S T g = ∏ e, f e (g e) := by
    unfold prob edges f
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  simp_rw [expand]
  rw [← Fintype.prod_sum f, ← total, Real.exp_sum]
  apply prod_le_prod
  · intro e _
    have hy' : 0 ≤ y := le_trans zero_le_one hy
    exact sum_nonneg fun σ _ => by unfold f; positivity
  intro e _
  unfold f t
  rw [← mul_sum, inv_mul_eq_div]
  exact mgf_exp _ _ hy

end
end Patterns.Matching
