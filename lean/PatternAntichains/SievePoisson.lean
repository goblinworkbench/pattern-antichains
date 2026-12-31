import PatternAntichains.Sieve
import PatternAntichains.Dependence

/-! Conditional Poisson estimate for avoidance of actual site sets.
The error is absolute on the conditional scale, and is multiplied by
the entire conditioning mass on the original scale. -/
namespace Patterns.Sites
open Finset Agreement Dependence
open Real (exp)
open scoped Classical
noncomputable section

variable {I J : Type*} [DecidableEq I]

theorem exp_linear_error {x : ℝ} (h : 0 ≤ x) :
    |(1-x) - exp (-x)| ≤ x^2 := by
  have lo := Real.add_one_le_exp (-x)
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hi
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo h]
  · linarith [sq_nonneg x]

theorem product_error (T : Finset J) (r : J → ℝ) {m : ℝ}
    (h : ∀ i ∈ T, 0 ≤ r i ∧ r i ≤ 1 ∧ r i ≤ m) :
    |(∏ i ∈ T, (1-r i)) - exp (-(∑ i ∈ T, r i))| ≤ T.card * m^2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hr,hu,hm⟩ := h i (mem_insert_self _ _)
    have prev := ih (fun j hj => h j (mem_insert_of_mem hj))
    have small := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (sum_nonneg (s := T) fun j hj => (h j (mem_insert_of_mem hj)).1))
    rw [prod_insert hi,sum_insert hi,neg_add,Real.exp_add,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub_le _ ((1-r i) * exp (-(∑ j ∈ T, r j))) _).trans (add_le_add ?_ ?_)
    · rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr)).trans prev
    · rw [← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) small).trans
        ((exp_linear_error hr).trans (pow_le_pow_left₀ hr hm _))

/-- Error for T events of mass at most m, each with at most N neighbors,
where each distinct neighboring joint probability is at most b. -/
def poissonError (T N : ℕ) (m b : ℝ) : ℝ := T * (N * (b + m^2) + m^2)

theorem poissonError_nonneg (T N : ℕ) (m : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ poissonError T N m b := by unfold poissonError; positivity

theorem poissonError_mono {T U : ℕ} (h : T ≤ U) (N : ℕ) (m : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    poissonError T N m b ≤ poissonError U N m b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

variable {s F : Finset I} {B : Finset (Finset I)} {p : ℝ}

def siteLaw (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I))
    (t : ↥s.powerset) : ℝ :=
  if F ⊆ t.val ∧ ∀ b ∈ B, ¬b ⊆ t.val then mass s (fun _ => p) t.val / sieve s p F B else 0

def hit (s R : Finset I) := univ.filter fun t : ↥s.powerset => R ⊆ t.val

theorem hit_law (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I))
    (R : Finset I) (L : J → Finset I) (U : Finset J) :
    chance (siteLaw s p F B) (hit s R ∩ avoid (fun i => hit s (L i)) U) =
      sieve s p (F ∪ R) (B ∪ U.image L) / sieve s p F B := by
  rw [chance,← filter_mem_eq_inter,hit,filter_filter,sum_filter]
  conv_rhs =>
    lhs
    rw [sieve,sum_filter,← sum_coe_sort]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro t _
  simp only [siteLaw,avoid,mem_filter,mem_univ,true_and,hit,union_subset_iff,
    forall_mem_union,forall_mem_image,div_eq_mul_inv]
  split_ifs <;> first | rfl | exact (zero_mul _).symm | tauto

theorem law_mass (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I)) (R : Finset I) :
    chance (siteLaw s p F B) (hit s R) = sieve s p (F ∪ R) B / sieve s p F B := by
  have h : avoid (fun _ : Unit => hit s R) ∅ = univ := by ext; simp [avoid]
  simpa only [h,inter_univ,image_empty,union_empty] using hit_law s p F B R (fun _ : Unit => R) ∅

theorem avoid_law (s : Finset I) (p : ℝ) (F : Finset I) (B : Finset (Finset I))
    (L : J → Finset I) (U : Finset J) :
    chance (siteLaw s p F B) (avoid (fun i => hit s (L i)) U) =
      sieve s p F (B ∪ U.image L) / sieve s p F B := by
  have z : hit s ∅ = univ := by ext; simp [hit]
  simpa only [z,univ_inter,union_empty] using hit_law s p F B ∅ L U

theorem hit_inter (s R W : Finset I) : hit s R ∩ hit s W = hit s (R ∪ W) := by
  ext t
  simp [hit,union_subset_iff]

/-- No assumptions about correlations between the initial forbidden sets.
It suffices to know the local rates even after forbidding non-neighbors,
and to count the sites in a hit and in a pair of distinct hits. -/
theorem sieve_poisson [Fintype J] (hp : 0 < p) (hp' : p < 1)
    (hF : F ⊆ s) (sub : ∀ b ∈ B, b ⊆ s)
    (T : Finset J) (L : J → Finset I) (r : J → ℝ) (adj : J → J → Prop)
    (n k N : ℕ)
    (valid : ∀ i ∈ T, L i ⊆ s ∧ Disjoint F (L i) ∧ n ≤ (L i).card)
    (size : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → adj i j → k ≤ (L i ∪ L j).card)
    (degree : ∀ i ∈ T, (T.filter (adj i)).card ≤ N)
    (localRate : ∀ i ∈ T, ∀ U ⊆ T, (∀ j ∈ U, ¬adj i j) →
      sieve s p (F ∪ L i) (B ∪ U.image L) = sieve s p F (B ∪ U.image L) * r i) :
    |sieve s p F (B ∪ T.image L) - sieve s p F B * exp (-(∑ i ∈ T, r i))| ≤
      sieve s p F B * poissonError T.card N (p^n) (p^k) := by
  have nonneg := sieve_nonneg hp.le hp'.le s F B
  rcases nonneg.eq_or_lt with hz|hz
  · have z := le_antisymm (sieve_mono hp.le hp'.le s F
      (show B ⊆ B ∪ T.image L from subset_union_left) |>.trans_eq hz.symm)
      (sieve_nonneg hp.le hp'.le _ _ _)
    rw [z,← hz,zero_mul,zero_mul,sub_zero,abs_zero]
  letI : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective
  let w := siteLaw s p F B
  let E := fun i => hit s (L i)
  have hw : ∀ t, 0 ≤ w t := by
    intro t
    unfold w siteLaw
    split
    · exact div_nonneg (mass_nonneg (fun _ _ => ⟨hp.le,hp'.le⟩) t.property) hz.le
    · exact le_rfl
  have hn : ∑ t, w t = 1 := by
    have z : hit s ∅ = univ := by ext; simp [hit]
    simpa only [z,union_empty,div_self hz.ne'] using law_mass s p F B ∅
  have marg (i) (hi : i ∈ T) : chance w (E i) = r i := by
    have m := localRate i hi ∅ (empty_subset _) (by simp)
    rw [image_empty,union_empty] at m
    rw [show E i = hit s (L i) from rfl,show w = siteLaw s p F B from rfl,
      law_mass,m,mul_div_cancel_left₀ _ hz.ne']
  have ind (i) (hi : i ∈ T) (U) (hu : U ⊆ T)
      (no : ∀ j ∈ U, j < i ∧ ¬adj i j) :
      chance w (E i ∩ avoid E U) = chance w (E i) * chance w (avoid E U) := by
    rw [marg i hi]
    unfold E w
    rw [hit_law,avoid_law,localRate i hi U hu (fun j hj => (no j hj).2)]
    ring
  have bound (R : Finset I) (a : R ⊆ s) (b : Disjoint F R) (d : ℕ) (c : d ≤ R.card) :
      chance w (hit s R) ≤ p^d := by
    unfold w
    rw [law_mass,div_le_iff₀ hz,mul_comm]
    exact (sieve_force_le hp.le hp'.le hF a b sub).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp'.le c) hz.le)
  have rm (i) (hi : i ∈ T) : 0 ≤ r i ∧ r i ≤ 1 ∧ r i ≤ p^n := by
    obtain ⟨a,b,c⟩ := valid i hi
    rw [← marg i hi]
    exact ⟨chance_nonneg hw _, (chance_mono hw (subset_univ _)).trans_eq hn, bound _ a b n c⟩
  have base := poisson_bound adj hw hn E T ind
  have localErr (i) (hi : i ∈ T) :
      (∑ j ∈ T with j < i ∧ adj i j,
        (chance w (E i ∩ E j) + chance w (E i) * chance w (E j))) ≤
      N * (p^k + (p^n)^2) := by
    let U := T.filter fun j => j < i ∧ adj i j
    have card : U.card ≤ N := (card_le_card (show U ⊆ T.filter (adj i) from
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)).trans (degree i hi)
    apply le_trans (b := ∑ _j ∈ U, (p^k + (p^n)^2))
    · apply sum_le_sum
      intro j hj
      obtain ⟨hj,lt,ne⟩ := mem_filter.mp hj
      obtain ⟨a,b,_⟩ := valid i hi
      obtain ⟨c,d,_⟩ := valid j hj
      rw [marg i hi,marg j hj,sq]
      apply add_le_add _ (mul_le_mul (rm i hi).2.2 (rm j hj).2.2 (rm j hj).1 (pow_nonneg hp.le _))
      unfold E
      rw [hit_inter]
      exact bound _ (union_subset a c) (disjoint_union_right.mpr ⟨b,d⟩) k (size i hi j hj lt.ne' ne)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)
  have prod := prod_congr (s₁ := T) rfl (fun i hi => congrArg (fun z : ℝ => 1-z) (marg i hi))
  change (∏ i ∈ T, (1-chance w (E i))) = ∏ i ∈ T, (1-r i) at prod
  rw [prod] at base
  have total := base.trans (sum_le_sum localErr)
  rw [sum_const,nsmul_eq_mul] at total
  have out := (abs_sub_le _ _ _).trans (add_le_add total (product_error T r rm))
  unfold E w at out
  rw [avoid_law] at out
  rw [poissonError,mul_add (T.card : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left out hz.le)
  conv_rhs => lhs; rw [← abs_of_pos hz]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hz.ne']

end
end Patterns.Sites
