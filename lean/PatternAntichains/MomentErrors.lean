import PatternAntichains.CenterBounds
import PatternAntichains.CorrectedMoment
import PatternAntichains.FirstPoisson

/-! Replace both random intensities using their finite mean-square
estimate. The first moment is two-sided and uniform in the graph.
The two draws in the second moment use the very same graph. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open Real (exp sqrt)
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

theorem avg_constant (hn : ∑ x, w x = 1) (r : ℝ) : avg w (fun _ => r) = r := by
  rw [avg,← sum_mul,hn,one_mul]

theorem avg_linear (hn : ∑ x, w x = 1) (a b : ℝ) (f : Ω → ℝ) :
    avg w (fun x => a + b * f x) = a + b * avg w f := by
  simp only [avg,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  rw [mul_sum]
  exact congrArg (a + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem avg_mono (hw : ∀ x, 0 ≤ w x) {f h : Ω → ℝ} (le : ∀ x, f x ≤ h x) :
    avg w f ≤ avg w h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (hw x)

theorem avg_abs_le (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1) (f : Ω → ℝ) (a : ℝ)
    {b : ℝ} (h : avg w (fun x => (f x - a)^2) ≤ b) : |avg w f - a| ≤ sqrt b := by
  have pos : 0 ≤ avg w (fun x => (f x - avg w f)^2) :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [avg_centered hn f] at h pos
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith only [h,pos,sq_nonneg (avg w f - avg w f)])

theorem exp_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a) - exp (-b)| ≤ |a-b| := by
  have one := exp_loss ha (abs_nonneg (a-b)) (by rw [abs_sub_comm]; exact le_abs_self (b-a))
  have two := exp_loss hb (abs_nonneg (a-b)) (le_abs_self (a-b))
  rw [abs_le]
  constructor <;> linarith only [one,two]

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V)

def Model.firstError (t : ℝ) := A.M₁ * (A.moveError 1 + sqrt (A.deviationBound t))

theorem Model.first_concentrated {t : ℝ} (ht : 0 ≤ t) :
    |A.moment (edgeSet g) 1 - A.correctedMass t| ≤ A.firstError t := by
  have d : |avg A.drawWeight (fun x => exp (-A.mu g x)) - exp (-t)| ≤
      sqrt (A.deviationBound t) := by
    apply avg_abs_le A.draw_nonneg A.draw_sum
    refine le_trans ?_ (A.mu_concentration g t)
    apply avg_mono A.draw_nonneg
    intro x
    rw [← sq_abs,← sq_abs (A.mu g x - t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (exp_lipschitz (A.mu_nonneg g x) ht) _
  rw [Model.firstError,mul_add,Model.correctedMass]
  refine (abs_sub_le _ (A.M₁ * avg A.drawWeight (fun x => exp (-A.mu g x))) _).trans
    (add_le_add (A.first_poisson g) ?_)
  rw [← mul_sub,abs_mul,abs_of_pos A.M₁_pos]
  exact mul_le_mul_of_nonneg_left d A.M₁_pos.le

/-- Move from full outcomes to the graph and the two independent
assignment draws, without treating their graph as independent copies. -/
theorem Model.regroup_avg (f : Graph C V → Draw (C × V) D → Draw (C × V) D → ℝ) :
    avg (fullWeight A.P A.Q) (fun w => f w.2 (regroup w).2.1 (regroup w).2.2) =
    avg prob (fun g => avg A.drawWeight (fun x => avg A.drawWeight (f g x))) := by
  rw [avg,← Equiv.sum_comp regroup.symm,Fintype.sum_prod_type,avg]
  apply sum_congr rfl
  intro g _
  rw [Fintype.sum_prod_type,avg,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [avg,mul_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [regroup_weight]
  change prob g * (A.drawWeight x * A.drawWeight u) * f g x u =
    prob g * (A.drawWeight x * (A.drawWeight u * f g x u))
  ring

theorem corrected_square {x y t F R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hf : 0 ≤ F) (hr : 0 ≤ R) :
    (F * (exp (-(x+y)) + R) - exp (-(t+t)))^2 ≤
      2 * (|F-1| + F * R)^2 + 4 * ((x-t)^2 + (y-t)^2) := by
  let u := exp (-(x+y))
  let v := exp (-(t+t))
  have err : |(F-1)*u + F*R| ≤ |F-1| + F*R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (show 0 < u from Real.exp_pos _),abs_of_nonneg (mul_nonneg hf hr)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg hx hy)))) le_rfl
  have h1 := pow_le_pow_left₀ (abs_nonneg _) err 2
  rw [sq_abs] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _)
    (exp_lipschitz (add_nonneg hx hy) (add_nonneg ht ht)) 2
  rw [sq_abs,sq_abs] at h2
  change (u - v)^2 ≤ _ at h2
  change (F*(u+R) - v)^2 ≤ _
  linarith only [h1,h2,sq_nonneg ((F-1)*u + F*R - (u-v)),sq_nonneg ((x-t)-(y-t))]

def Model.replacementBound (m t : ℝ) :=
  2 * (|A.lineFactor - 1| + A.lineFactor * A.pairError (2*m))^2 + 8 * A.deviationBound t

theorem Model.replacement_le {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    A.replacementError m t ≤ A.replacementBound m t := by
  let r := 2 * (|A.lineFactor - 1| + A.lineFactor * A.pairError (2*m))^2
  let f := fun (g : Graph C V) (x : Draw (C × V) D) => (A.mu g x - t)^2
  let k := fun (g : Graph C V) x u => r + 4 * (f g x + f g u)
  have up (w : Outcome C V (Fin D)) :
      (A.corrected m w - exp (-(t+t)))^2 ≤ k w.2 (regroup w).2.1 (regroup w).2.2 :=
    corrected_square (A.mu_nonneg _ _) (A.mu_nonneg _ _) ht A.lineFactor_pos.le
      (A.pairError_nonneg (by positivity))
  refine (avg_mono (full_nonneg A.P A.Q) up).trans ?_
  rw [A.regroup_avg k]
  refine le_trans ?_ (avg_constant (w := prob (C := C) (V := V)) prob_sum
    (A.replacementBound m t)).le
  apply avg_mono prob_nonneg
  intro g
  have eq (x) : avg A.drawWeight (k g x) =
      r + 4 * avg A.drawWeight (f g) + 4 * f g x := by
    have p : k g x = fun u => (r + 4 * f g x) + 4 * f g u := by
      funext u
      unfold k
      ring
    rw [p,avg_linear A.draw_sum]
    ring
  simp_rw [eq]
  rw [avg_linear A.draw_sum]
  change r + 4 * avg A.drawWeight (f g) + 4 * avg A.drawWeight (f g) ≤ r + 8 * A.deviationBound t
  have bound : avg A.drawWeight (f g) ≤ A.deviationBound t := A.mu_concentration g t
  linarith only [bound]

end
end Patterns.Trial
