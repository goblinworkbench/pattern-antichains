import PatternAntichains.Exceptions

/-! Elementary local dependence estimate from §6.2. Events are finite
sets of outcomes. Independence is required only from the simultaneous
avoidance of previous non-neighbors. -/
namespace Patterns.Dependence
open Finset
open scoped Classical
noncomputable section

variable {Ω J : Type*} [Fintype Ω] [DecidableEq Ω] [LinearOrder J]

def chance (w : Ω → ℝ) (A : Finset Ω) := ∑ x ∈ A, w x

def avoid (E : J → Finset Ω) (s : Finset J) :=
  univ.filter fun x => ∀ j ∈ s, x ∉ E j

variable {w : Ω → ℝ} {E : J → Finset Ω} (adj : J → J → Prop)

omit [Fintype Ω] [DecidableEq Ω] in
theorem chance_mono (hw : ∀ x, 0 ≤ w x) {A B : Finset Ω} (h : A ⊆ B) :
    chance w A ≤ chance w B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x

omit [Fintype Ω] [DecidableEq Ω] in
theorem chance_nonneg (hw : ∀ x, 0 ≤ w x) (A : Finset Ω) : 0 ≤ chance w A :=
  sum_nonneg fun x _ => hw x

omit [LinearOrder J] in
theorem restrict_avoid (E : J → Finset Ω) (s : Finset J) (i : J) :
    avoid E s ⊆ avoid E (s.filter fun j => ¬ adj i j) := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hx).2 j (mem_filter.mp hj).1⟩

omit [LinearOrder J] in
/-- Deleting neighboring tests can add only outcomes hit by some neighbor. -/
theorem remove_neighbors (hw : ∀ x, 0 ≤ w x) (E : J → Finset Ω)
    (s : Finset J) (i : J) (A : Finset Ω) :
    chance w (A ∩ avoid E (s.filter fun j => ¬ adj i j)) ≤
      chance w (A ∩ avoid E s) + ∑ j ∈ s with adj i j, chance w (A ∩ E j) := by
  let B := A ∩ avoid E s
  let U := A ∩ avoid E (s.filter fun j => ¬ adj i j)
  have sub : B ⊆ U := inter_subset_inter Subset.rfl (restrict_avoid adj E s i)
  have h := Far.cover_sum hw (E := U \ B) (s.filter (adj i)) (fun j => A ∩ E j) (by
    intro x hx
    obtain ⟨hx, nb⟩ := mem_sdiff.mp hx
    obtain ⟨ha, hu⟩ := mem_inter.mp hx
    have bad : ¬ ∀ j ∈ s, x ∉ E j := fun h => nb (mem_inter.mpr
      ⟨ha, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    push Not at bad
    obtain ⟨j, hj, he⟩ := bad
    have hji : adj i j := by
      by_contra hn
      exact (mem_filter.mp hu).2 j (mem_filter.mpr ⟨hj, hn⟩) he
    exact ⟨j, mem_filter.mpr ⟨hj, hji⟩, mem_inter.mpr ⟨ha, he⟩⟩)
  change (∑ x ∈ U, w x) ≤ (∑ x ∈ B, w x) + _
  rw [← sum_sdiff sub, add_comm]
  exact add_le_add le_rfl h

/-- One step of the recurrence, given independence from the non-neighbors. -/
theorem avoid_step (hw : ∀ x, 0 ≤ w x) (E : J → Finset Ω) (s : Finset J) (i : J)
    (ind : chance w (E i ∩ avoid E (s.filter fun j => ¬adj i j)) =
      chance w (E i) * chance w (avoid E (s.filter fun j => ¬adj i j))) :
    |chance w (avoid E (insert i s)) - (1 - chance w (E i)) * chance w (avoid E s)| ≤
      ∑ j ∈ s with adj i j, (chance w (E i ∩ E j) + chance w (E i) * chance w (E j)) := by
  have upd : chance w (avoid E (insert i s)) + chance w (E i ∩ avoid E s) =
      chance w (avoid E s) := by
    have h : avoid E (insert i s) = avoid E s \ (E i ∩ avoid E s) := by
      ext x
      simp [avoid]
      tauto
    rw [h]
    exact sum_sdiff inter_subset_right
  have k := remove_neighbors adj hw E s i univ
  simp only [univ_inter] at k
  have u := remove_neighbors adj hw E s i (E i)
  have v := chance_mono hw (inter_subset_inter (show E i ⊆ E i from Subset.rfl) (restrict_avoid adj E s i))
  have t := chance_mono hw (restrict_avoid adj E s i)
  have pp := chance_nonneg hw (E i)
  have a := mul_le_mul_of_nonneg_left k pp
  have b := mul_le_mul_of_nonneg_left t pp
  have c : 0 ≤ ∑ j ∈ s with adj i j, chance w (E i ∩ E j) :=
    sum_nonneg fun _ _ => chance_nonneg hw _
  have d : 0 ≤ ∑ j ∈ s with adj i j, chance w (E j) :=
    sum_nonneg fun _ _ => chance_nonneg hw _
  have e := mul_nonneg pp d
  rw [sum_add_distrib, ← mul_sum, abs_le]
  constructor <;> linarith

/-- The paper's finite Poisson bound. Every unordered interacting pair is
charged once, through its later endpoint. The order can be arbitrary. -/
theorem poisson_bound (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (E : J → Finset Ω) (T : Finset J)
    (ind : ∀ i ∈ T, ∀ s ⊆ T, (∀ j ∈ s, j < i ∧ ¬adj i j) →
      chance w (E i ∩ avoid E s) = chance w (E i) * chance w (avoid E s)) :
    |chance w (avoid E T) - ∏ i ∈ T, (1 - chance w (E i))| ≤
      ∑ i ∈ T, ∑ j ∈ T with j < i ∧ adj i j,
        (chance w (E i ∩ E j) + chance w (E i) * chance w (E j)) := by
  induction T using Finset.induction_on_max with
  | h0 => simp [avoid, chance, hn]
  | step i s lt ih =>
    have hi : i ∉ s := fun h => (lt i h).false
    have sub : s ⊆ insert i s := subset_insert _ _
    have prior := ih (fun j hj t ht => ind j (sub hj) t (ht.trans sub))
    have now := avoid_step adj hw E s i (ind i (mem_insert_self _ _) _
      ((filter_subset _ _).trans sub) (fun j hj =>
        ⟨lt j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩))
    have same (k) (hk : k ∈ s) :
        (insert i s).filter (fun j => j < k ∧ adj k j) = s.filter (fun j => j < k ∧ adj k j) := by
      rw [filter_insert, if_neg (fun h => (lt k hk).not_gt h.1)]
    have cur : (insert i s).filter (fun j => j < i ∧ adj i j) = s.filter (adj i) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h, hlt, ha⟩
        exact ⟨h.resolve_left hlt.ne, ha⟩
      · rintro ⟨h, ha⟩
        exact ⟨Or.inr h, lt j h, ha⟩
    rw [prod_insert hi, sum_insert hi, cur]
    refine (abs_sub_le _ ((1 - chance w (E i)) * chance w (avoid E s)) _).trans
      (add_le_add now ?_)
    have p1 : chance w (E i) ≤ 1 := (chance_mono hw (subset_univ _)).trans_eq hn
    have p0 := chance_nonneg hw (E i)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr p1)]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ p0))
    apply prior.trans
    apply le_of_eq
    exact sum_congr rfl fun j hj => by rw [same j hj]

/-- The one-sided version needed in Step 7 does not need a separate
sum-of-squares error, since the independent product is bounded above by
the exponential of the negative mean. -/
theorem poisson_upper (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (E : J → Finset Ω) (T : Finset J)
    (ind : ∀ i ∈ T, ∀ s ⊆ T, (∀ j ∈ s, j < i ∧ ¬adj i j) →
      chance w (E i ∩ avoid E s) = chance w (E i) * chance w (avoid E s)) :
    chance w (avoid E T) ≤ Real.exp (-(∑ i ∈ T, chance w (E i))) +
      ∑ i ∈ T, ∑ j ∈ T with j < i ∧ adj i j,
        (chance w (E i ∩ E j) + chance w (E i) * chance w (E j)) := by
  have h := (abs_le.mp (poisson_bound adj hw hn E T ind)).2
  have hprod : (∏ i ∈ T, (1 - chance w (E i))) ≤ Real.exp (-(∑ i ∈ T, chance w (E i))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro i _
      exact sub_nonneg.mpr ((chance_mono hw (subset_univ _)).trans_eq hn)
    intro i _
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  linarith

end
end Patterns.Dependence
