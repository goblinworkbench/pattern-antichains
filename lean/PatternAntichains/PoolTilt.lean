import PatternAntichains.Threshold

namespace Patterns.Trial
open Finset Matching Moment Sites Agreement
open Real (exp log)
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {D : ℕ}

theorem Pool.compare (P : Pool I D) {q u : ℝ} (h : q ≤ u) (hu : u < 1) :
    P.norm u ≤ P.norm q ∧
    P.norm q ≤ exp (Fintype.card I * (D:ℝ) * ((u-q)/(1-u))) * P.norm u := by
  have z := sub_pos.mpr hu
  have pos := h.trans_lt hu
  let v := (u-q)/(1-u)
  have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr h) z.le
  have low (i) : P.total u i ≤ P.total q i :=
    sum_le_sum fun a _ => pow_le_pow_left₀ z.le (by linarith) _
  have high (i) : P.total q i ≤ exp (D*v)*P.total u i := by
    rw [total,total,Finset.mul_sum]
    apply sum_le_sum
    intro a _
    let k := (below (P.labels i) a.val).card
    have kd : k ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have eq : 1-q = (1+v)*(1-u) := by
      unfold v
      field_simp
      ring
    rw [eq,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg z.le _)
    have t := pow_le_pow_left₀ (by positivity : 0 ≤ 1+v)
      (show 1+v ≤ exp v by rw [add_comm]; exact Real.add_one_le_exp _) k
    refine t.trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast kd) vp
  constructor
  · exact Finset.prod_le_prod (fun i _ => (P.total_pos u hu i).le) (fun i _ => low i)
  have e := Finset.prod_le_prod (s := univ) (fun i _ => (P.total_pos q pos i).le)
    (fun i _ => high i)
  rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_nat_mul,← mul_assoc] at e
  exact e

variable {c K : ℝ} (w : Paper c K)

def Paper.fair : Paper c K where
  C := w.C
  V := w.V
  D := w.D
  k := w.k
  size := w.size
  degree := w.degree
  A := w.A.fair
  window := by
    change (w.D:ℝ)^2*|1/2-1/2| ≤ K
    rw [sub_self,abs_zero,mul_zero]
    exact le_trans (by positivity) w.window
  hub := w.hub
  left := w.left
  right := w.right
  special := w.special

def Paper.shifted := 2*w.A.p = 1 - 1/w.x^2
def Paper.steps := Fintype.card w.C * Fintype.card (w.C × w.V)
def Paper.extra := 2*w.α * (w.x*w.fair.A.q/(1-w.fair.A.q))

theorem Paper.mass_pos : 0 < w.M := mul_pos w.A.M₁_pos (Real.exp_pos _)

theorem Paper.q_change (e : w.shifted) :
    w.A.q ≤ w.fair.A.q ∧
      w.fair.A.q-w.A.q ≤ w.d * (1/w.x^2) * w.fair.A.q := by
  have p := w.A.pos
  have t := w.x_pos
  have y : 0 < 2*w.A.p := by positivity
  have u : 2*w.A.p ≤ 1 := by rw [e]; exact sub_le_self _ (by positivity)
  have f : w.A.q = (2*w.A.p)^Fintype.card w.C * w.fair.A.q := by
    change w.A.p^_ = _ * (1/2:ℝ)^Fintype.card w.C
    rw [← mul_pow,show 2*w.A.p*(1/2) = w.A.p by ring]
  rw [f]
  refine ⟨mul_le_of_le_one_left w.fair.A.q_pos.le (pow_le_one₀ y.le u),?_⟩
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/w.x^2) by
    unfold shifted at e; linarith) (Fintype.card w.C)
  rw [show 1 + -(1/w.x^2) = 2*w.A.p by exact e.symm] at h
  rw [← one_sub_mul]
  apply mul_le_mul_of_nonneg_right _ w.fair.A.q_pos.le
  unfold d
  linarith

theorem Paper.compare (e : w.shifted) :
    w.fair.M * (2*w.A.p)^w.steps ≤ w.M ∧
      w.M ≤ w.fair.M * (2*w.A.p)^w.steps * exp w.extra := by
  obtain ⟨hq,hu⟩ := w.q_change e
  obtain ⟨a,b⟩ := w.A.left.compare hq w.fair.A.q_lt
  obtain ⟨f,g⟩ := w.A.right.compare hq w.fair.A.q_lt
  have low := mul_le_mul a f (w.A.right.norm_pos _ w.fair.A.q_lt).le
    (w.A.left.norm_pos _ w.A.q_lt).le
  have high := mul_le_mul b g (w.A.right.norm_pos _ w.A.q_lt).le
    ((w.A.left.norm_pos _ w.A.q_lt).le.trans b)
  rw [mul_mul_mul_comm,← Real.exp_add] at high
  have upper : w.h*w.x*((w.fair.A.q-w.A.q)/(1-w.fair.A.q)) +
      w.h*w.x*((w.fair.A.q-w.A.q)/(1-w.fair.A.q)) ≤ w.extra := by
    rw [← two_mul,extra,Paper.α]
    have v := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hu (sub_pos.mpr w.fair.A.q_lt).le)
      (mul_pos w.h_pos w.x_pos).le
    refine (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  have extra := high.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr upper)
    (mul_pos (w.A.left.norm_pos _ w.fair.A.q_lt)
      (w.A.right.norm_pos _ w.fair.A.q_lt)).le)
  let P := fun q => w.A.left.norm q * w.A.right.norm q
  have scale : w.fair.M * (2*w.A.p)^w.steps =
      w.A.p^w.steps * exp (-w.t) * P w.fair.A.q := by
    rw [Paper.M,Model.correctedMass,Model.normalizer]
    change (1/2:ℝ)^w.steps * P w.fair.A.q * exp (-w.t) * _ = _
    rw [show w.A.p^w.steps = (1/2:ℝ)^w.steps * (2*w.A.p)^w.steps by
      rw [← mul_pow,show 1/2*(2*w.A.p) = w.A.p by ring]]
    ring
  rw [scale,Paper.M,Model.correctedMass,Model.normalizer]
  have pp := (mul_pos (pow_pos w.A.pos w.steps) (Real.exp_pos (-w.t))).le
  change w.A.p^w.steps * exp (-w.t) * P w.fair.A.q ≤
    w.A.p^w.steps * P w.A.q * exp (-w.t) ∧ _ ≤ _
  constructor
  · rw [mul_right_comm _ (P w.A.q)]
    exact mul_le_mul_of_nonneg_left low pp
  convert mul_le_mul_of_nonneg_left extra pp using 1
  · unfold steps
    ring
  unfold P
  ring

end
end Patterns.Trial
