import PatternAntichains.Draws
import PatternAntichains.Moment

/-! Actual availability sets, the geometric single-change tilt and M₁ (§6).
The label alphabet is Fin D. Site tables use the corresponding natural numbers. -/
namespace Patterns.Trial
open Finset Moment Far
open scoped Classical
noncomputable section

variable {I : Type} {D d : ℕ}

structure Pool (I : Type) (D : ℕ) where
  labels : I → Finset (Fin D)
  exists_label : ∀ i, (labels i).Nonempty

def below (s : Finset (Fin D)) (a : ℕ) := s.filter fun b => b.val < a

/-- Gaps in availability do not count towards a label's rank. -/
theorem geometric (s : Finset (Fin D)) (q : ℝ) :
    (∑ a ∈ s, (1-q)^(below s a.val).card) * q = 1 - (1-q)^s.card := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step a s ha ih =>
    have out : a ∉ s := fun h => (ha a h).false
    have last : below (insert a s) a.val = s := by
      ext b
      simp only [below, mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left (fun e => h.2.ne (congrArg Fin.val e)),
        fun h => ⟨Or.inr h,ha b h⟩⟩
    have old (b) (hb : b ∈ s) : below (insert a s) b.val = below s b.val := by
      simp [below, filter_insert, (ha b hb).not_gt]
    rw [sum_insert out,last,sum_congr rfl (fun b hb => congrArg
      (fun t : Finset (Fin D) => (1-q)^t.card) (old b hb)),add_mul,ih,
      card_insert_of_notMem out,pow_succ]
    ring

namespace Pool
variable (A : Pool I D) (q : ℝ)

def total (i : I) := ∑ a ∈ A.labels i, (1-q)^(below (A.labels i) a.val).card

theorem total_pos (hq : q < 1) (i : I) : 0 < A.total q i :=
  sum_pos (fun _ _ => pow_pos (sub_pos.mpr hq) _) (A.exists_label i)

def law (hq : q < 1) : LabelLaw I (Fin D) where
  w i a := if a ∈ A.labels i then (1-q)^(below (A.labels i) a.val).card / A.total q i else 0
  pos i a := by
    split
    · exact div_nonneg (pow_nonneg (sub_nonneg.mpr hq.le) _) (A.total_pos q hq i).le
    · exact le_rfl
  total i := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (A.total_pos q hq i).ne'

theorem supported (hq : q < 1) (i : I) (a : Fin D) :
    0 < (A.law q hq).w i a ↔ a ∈ A.labels i := by
  simp only [law]
  split
  · exact iff_of_true (div_pos (pow_pos (sub_pos.mpr hq) _) (A.total_pos q hq i)) ‹_›
  · simp_all

variable [Fintype I]

def countBelow (x : I → ℕ) := ∑ i, (below (A.labels i) (x i)).card

def weight (hq : q < 1) (x : I → Fin D) := ∏ i, (A.law q hq).w i (x i)

def norm := ∏ i, A.total q i

theorem norm_pos (hq : q < 1) : 0 < A.norm q :=
  prod_pos fun i _ => A.total_pos q hq i

theorem weight_eq (hq : q < 1) (x : I → Fin D) :
    A.weight q hq x = if ∀ i, x i ∈ A.labels i
      then (1-q)^A.countBelow (Fin.val ∘ x) / A.norm q else 0 := by
  by_cases h : ∀ i, x i ∈ A.labels i
  · rw [if_pos h]
    simp only [weight, law, h, if_true, prod_div_distrib, prod_pow_eq_pow_sum,
      countBelow, Function.comp_apply, norm]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [law, hi])

theorem weight_sum (hq : q < 1) [DecidableEq I] :
    (∑ x, A.weight q hq x) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (A.law q hq).w]
  simp [(A.law q hq).total]

/-- The factor contributed by one side in the paper's formula for M₁. -/
def side := ∏ i, (1 - (1-q)^(A.labels i).card) / Real.sqrt q

theorem side_eq (hq : 0 < q) :
    A.side q = A.norm q * Real.sqrt q ^ Fintype.card I := by
  have term (i) : (1 - (1-q)^(A.labels i).card) / Real.sqrt q =
      A.total q i * Real.sqrt q := by
    rw [← geometric, div_eq_iff (Real.sqrt_pos.mpr hq).ne', mul_assoc,
      Real.mul_self_sqrt hq.le]
    rfl
  simp_rw [side,term,prod_mul_distrib,prod_const,card_univ,norm]

end Pool

structure Model (I : Type) (D d : ℕ) where
  left : Pool I D
  right : Pool I D
  p : ℝ
  pos : 0 < p
  lt : p < 1
  degree : 0 < d

abbrev Draw (I : Type) (D : ℕ) := (I → Fin D) × (I → Fin D)

def assignment (x : Draw I D) : Assignment I I := (Fin.val ∘ x.1, Fin.val ∘ x.2)

theorem assignment_injective : Function.Injective (assignment (I := I) (D := D)) := by
  intro x y e
  exact Prod.ext (funext fun i => Fin.ext (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Fin.ext (congrFun (congrArg Prod.snd e) i))

namespace Model
variable (K : Model I D d)

def q := K.p^d
theorem q_pos : 0 < K.q := pow_pos K.pos _
theorem q_lt : K.q < 1 := pow_lt_one₀ K.pos.le K.lt K.degree.ne'

def P := K.left.law K.q K.q_lt
def Q := K.right.law K.q K.q_lt

def valid (x : Draw I D) := (∀ i, x.1 i ∈ K.left.labels i) ∧ (∀ j, x.2 j ∈ K.right.labels j)

def tables : TableSystem I I where
  edge _ _ := False
  site _ _ _ _ := False
  left i a := a ∈ (K.left.labels i).image Fin.val
  right j b := b ∈ (K.right.labels j).image Fin.val

variable [Fintype I]

def singles (x : Assignment I I) := K.left.countBelow x.1 + K.right.countBelow x.2
def base (x : Assignment I I) := (1-K.q)^K.singles x
def M₁ := K.left.side K.q * K.right.side K.q
def drawWeight (x : Draw I D) :=
  K.left.weight K.q K.q_lt x.1 * K.right.weight K.q K.q_lt x.2

theorem base_pos (x) : 0 < K.base x := pow_pos (sub_pos.mpr K.q_lt) _

theorem normalizer :
    K.M₁ = K.p^(d * Fintype.card I) * (K.left.norm K.q * K.right.norm K.q) := by
  rw [M₁, Pool.side_eq _ _ K.q_pos, Pool.side_eq _ _ K.q_pos, pow_mul,
    show K.p ^ d = K.q from rfl, mul_mul_mul_comm, ← mul_pow,
    Real.mul_self_sqrt K.q_pos.le,mul_comm]

theorem M₁_pos : 0 < K.M₁ := by
  rw [normalizer]
  exact mul_pos (pow_pos K.pos _) (mul_pos (K.left.norm_pos _ K.q_lt)
    (K.right.norm_pos _ K.q_lt))

theorem draw_eq (x : Draw I D) : K.drawWeight x =
    if K.valid x then K.p^(d * Fintype.card I) * K.base (assignment x) / K.M₁ else 0 := by
  rw [drawWeight, Pool.weight_eq, Pool.weight_eq, valid]
  by_cases hl : ∀ i, x.1 i ∈ K.left.labels i
  · rw [if_pos hl]
    by_cases hr : ∀ i, x.2 i ∈ K.right.labels i
    · rw [if_pos hr,if_pos ⟨hl,hr⟩,normalizer,mul_div_mul_left _ _ (pow_ne_zero _ K.pos.ne'),
        base,singles,assignment,pow_add,div_mul_div_comm]
    · rw [if_neg hr,if_neg (fun h => hr h.2),mul_zero]
  · rw [if_neg hl,zero_mul,if_neg (fun h => hl h.1)]

variable [DecidableEq I]

theorem draw_sum : (∑ x, K.drawWeight x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [drawWeight, ← mul_sum, Pool.weight_sum,mul_one]

/-- Identity (M1) as a sum over precisely the available assignments. -/
theorem single_sum :
    (∑ x : Draw I D with K.valid x, K.p^(d * Fintype.card I) * K.base (assignment x)) =
      K.M₁ := by
  have h := K.draw_sum
  simp_rw [K.draw_eq] at h
  simp only [← sum_filter, div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv, div_eq_iff K.M₁_pos.ne',one_mul] at h
  exact h

end Model
end
end Patterns.Trial
