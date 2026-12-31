import PatternAntichains.Agreement

/-! Section 6.5, Steps 3–5. After the graph average, the exponential
majorant can be squared below the right-count cutoff. Graph-dependent
exceptions require a different estimate on moderate labels. -/
namespace Patterns.Far
open Finset Agreement
open Real (exp)
noncomputable section

/-- Finite Cauchy–Schwarz with the probability weights on both sides. -/
theorem weighted_cs {I : Type*} (s : Finset I) (w f g : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (f i * g i)) ^ 2 ≤
      (∑ i ∈ s, w i * (f i)^2) * ∑ i ∈ s, w i * (g i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have eq (a b : I → ℝ) : (∑ i ∈ s, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)) =
      ∑ i ∈ s, w i * (a i * b i) := by
    apply sum_congr rfl
    intro i hi
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi)]
  rw [eq] at h
  simp only [sq, eq] at h ⊢
  exact h

/-- An event may be any subset of the region carrying the second moment. -/
theorem discard {I : Type*} {s t : Finset I} {w f : I → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : t ⊆ s)
    {C : ℝ} (hC : (∑ i ∈ s, w i * (f i)^2) ≤ C) :
    (∑ i ∈ t, w i * f i)^2 ≤ (∑ i ∈ t, w i) * C := by
  have h := weighted_cs t w (fun _ => 1) f (fun i hi => hw i (ht hi))
  simp only [one_mul, one_pow, mul_one] at h
  exact le_trans h (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg ht fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _)).trans hC)
    (sum_nonneg fun i hi => hw i (ht hi)))

variable {L R : Type*} [DecidableEq L] [DecidableEq R]
variable {l : Finset L} {r : Finset R} {p : L → ℝ} {q : R → ℝ} {β z : ℝ}

/-- Y with z = ζd/h. The two arguments are agreement counts. -/
def majorant (β z : ℝ) (a b : ℕ) : ℝ :=
  exp (β * (a + (b : ℝ)) + z * a * b)

/-- Right sets first, to sum over the left sets on each inner fiber. -/
def below (l : Finset L) (r : Finset R) (z : ℝ) :=
  (r.powerset.filter fun t => z * t.card ≤ 1) ×ˢ l.powerset

def law (l : Finset L) (r : Finset R) (p : L → ℝ) (q : R → ℝ)
    (e : Finset R × Finset L) := mass r q e.1 * mass l p e.2

/-- The residual coefficient of the right count after integrating out
the independent left count. -/
def slope (β z A : ℝ) := 2*β + 2*z*A

def bound (β z A B : ℝ) := exp (2*β*A + B * slope β z A)

/-- The cutoff is needed only in this inner sum. -/
theorem left_sum (hp : ∀ i ∈ l, 0 ≤ p i ∧ p i ≤ 1)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hz : 0 ≤ z)
    {b : ℕ} (cut : z*b ≤ 1) :
    (∑ t ∈ l.powerset, mass l p t * (majorant β z t.card b)^2) ≤
      exp (2*β*rate l p) * exp (b * slope β z (rate l p)) := by
  let x := 2*β + 2*z*b
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 3 := by unfold x; linarith
  calc
    _ = exp (2*β*b) * ∑ t ∈ l.powerset, mass l p t * exp (t.card * x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [majorant, sq, ← Real.exp_add, mul_left_comm (exp _), ← Real.exp_add]
      unfold x
      ring_nf
    _ ≤ exp (2*β*b) * exp (rate l p * x) :=
      mul_le_mul_of_nonneg_left (mgf_le hp hx hx') (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      unfold x slope
      ring_nf

/-- Step 3. Finite truncated second moment with explicit constants.
There is no assertion about the square on the complementary tail. -/
theorem truncated_square (hp : ∀ i ∈ l, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ j ∈ r, 0 ≤ q j ∧ q j ≤ 1)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hz : 0 ≤ z)
    (hs : slope β z (rate l p) ≤ 3) :
    (∑ e ∈ below l r z, law l r p q e * (majorant β z e.2.card e.1.card)^2) ≤
      bound β z (rate l p) (rate r q) := by
  let x := slope β z (rate l p)
  have hx : 0 ≤ x := by
    have := rate_nonneg hp
    unfold x slope
    positivity
  let T := r.powerset.filter fun t => z * t.card ≤ 1
  rw [below, sum_product]
  calc
    _ ≤ exp (2*β*rate l p) * ∑ t ∈ T, mass r q t * exp (t.card * x) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht', cut⟩ := mem_filter.mp ht
      simp only [law, mul_assoc (mass r q t), ← mul_sum]
      rw [mul_left_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (left_sum hp hb hb' hz cut) (mass_nonneg hq ht')
    _ ≤ exp (2*β*rate l p) * exp (rate r q * x) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply le_trans _ (mgf_le hq hx hs)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun t ht _ => mul_nonneg (mass_nonneg hq ht) (Real.exp_pos _).le)
    _ = _ := (Real.exp_add _ _).symm

/-- Step 4. On a label-only exceptional set below the cut, control the
weighted cost by its probability. W may be the graph-averaged rough weight.
Only a first-moment comparison with Y is assumed. -/
theorem exceptional (hp : ∀ i ∈ l, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ j ∈ r, 0 ≤ q j ∧ q j ≤ 1)
    (hb : 0 ≤ β) (hb' : 2*β ≤ 1) (hz : 0 ≤ z)
    (hs : slope β z (rate l p) ≤ 3)
    (E : Finset (Finset R × Finset L)) (hE : E ⊆ below l r z)
    (W : Finset R × Finset L → ℝ)
    (hW : ∀ e ∈ E, 0 ≤ W e ∧ W e ≤ majorant β z e.2.card e.1.card) :
    (∑ e ∈ E, law l r p q e * W e)^2 ≤
      (∑ e ∈ E, law l r p q e) * bound β z (rate l p) (rate r q) := by
  have hw (e) (he : e ∈ below l r z) : 0 ≤ law l r p q e := by
    obtain ⟨hr, hl⟩ := mem_product.mp he
    exact mul_nonneg (mass_nonneg hq (mem_filter.mp hr).1) (mass_nonneg hp hl)
  refine le_trans ?_ (discard hw hE (truncated_square hp hq hb hb' hz hs))
  apply pow_le_pow_left₀
  · exact sum_nonneg fun e he => mul_nonneg (hw e (hE he)) (hW e he).1
  · exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hW e he).2 (hw e (hE he))

end
end Patterns.Far
