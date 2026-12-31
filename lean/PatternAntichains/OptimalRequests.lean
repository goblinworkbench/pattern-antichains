import PatternAntichains.GeometricSum

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

/-- Here m is the number of extra lengths. -/
def restrictedValue (u : ℝ) (m : ℕ) := u*(1+m*(1-u^(1/(m:ℝ))))
def fullValue (u : ℝ) := u*(1+log (1/u))

variable {u ε : ℝ}

theorem zero_value : restrictedValue u 0 = u := by simp [restrictedValue]

theorem one_request (a : 0 < u) (b : u ≤ 1) (e : (1/2:ℝ)^l < ε) :
    ∃ Q : Request l, Q.r = 1 ∧ Q.b = u-ε ∧ Q.legal (prices u) := by
  refine ⟨⟨bottomPart l u,fun _ => 0,1,u-ε⟩,rfl,rfl,?_,?_,?_,?_⟩
  · intro i hi
    have t := (mem_filter.mp hi).2
    have j : heightAt u i = u := max_eq_left t
    change prices u i ≤ 0
    simp [prices,menuPrice,j,div_self a.ne',ordinate]
  · exact fun _ _ _ _ h => (lt_irrefl _ h).elim
  · apply le_trans (card_le_card (t := ({0} : Finset ℝ)) _)
    · simp
    intro z h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_singleton_self _
  change u-ε < profile (bottomPart l u) (fun _ => 0)
  simp only [profile,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,
    zero_div,Real.exp_zero,mul_one,sum_const,nsmul_eq_mul]
  linarith [(bottom_weights l a.le b).1]

theorem power_steps (a : 0 < u) (b : u ≤ 1) (h : 0 < m) :
    ∃ S : Steps, S.u = u ∧ S.m = m ∧ S.value = restrictedValue u m := by
  let S : Steps := ⟨u^(1/(m:ℝ)),m,Real.rpow_pos_of_pos a _,
    Real.rpow_le_one a.le b (by positivity)⟩
  have e : S.u = u := by
    change (u^(1/(m:ℝ)))^m = u
    rw [← Real.rpow_natCast,← Real.rpow_mul a.le,one_div,inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  exact ⟨S,e,rfl,by rw [Steps.value,e]; rfl⟩

theorem optimal_request (a : 0 < u) (b : u ≤ 1) (e : (1/2:ℝ)^l < ε) (m : ℕ) :
    ∃ Q : Request l, Q.r = m+1 ∧ Q.b = restrictedValue u m-ε ∧ Q.legal (prices u) := by
  by_cases h : m = 0
  · subst m
    rw [zero_value]
    exact one_request a b e
  obtain ⟨S,v,r,c⟩ := power_steps a b (Nat.pos_of_ne_zero h)
  rw [← c,← r,← v]
  refine ⟨⟨univ,fun i => S.z (S.bucket i),S.m+1,S.value-ε⟩,rfl,rfl,
    fun i _ => S.reached i,fun _ _ _ _ => S.ordered,S.groups l,?_⟩
  change S.value-ε < S.total l
  linarith [S.rounding l]

def CloseTo (N : ℕ) (u ε : ℝ) (s : ℕ) (σ π : Pattern) :=
  π.len = N ∧ σ ≤ π ∧ fraction σ π < u+ε ∧
    ∀ m ≤ s, restrictedValue u m-ε < (widthAtMost σ π (m+1):ℝ)/central N

theorem approach (a : 0 < u) (b : u ≤ 1) (p : 0 < ε) (s : ℕ) :
    ∀ᶠ N in atTop, ∃ σ π, CloseTo N u ε s σ π := by
  obtain ⟨l,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const p).exists
  choose Q r t j using fun i : Fin (s+1) => optimal_request a b h i.val
  filter_upwards [joint_menu (prices_anti a) (fun i =>
    lt_of_le_of_lt (level_price a b i) (lt_add_of_pos_right u p)) j]
    with N z
  obtain ⟨σ,π,e,g,v,q⟩ := z
  refine ⟨σ,π,e,g,?_,?_⟩
  · rw [fraction,e]
    exact (div_lt_iff₀ (central_pos _)).mpr v
  intro m hm
  let i : Fin (s+1) := ⟨m,by omega⟩
  have c := q i
  rw [Request.hit,r,t] at c
  exact (lt_div_iff₀ (central_pos _)).mpr c

end
end Patterns.Array
