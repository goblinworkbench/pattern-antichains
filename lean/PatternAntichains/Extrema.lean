import PatternAntichains.SharpValues

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def allIntervals (n : ℕ) : Finset (Pattern × Pattern) :=
  univ.biUnion fun p : Equiv.Perm (Fin n) =>
    (interval (increasing 0) ⟨n,p⟩).image fun σ => (σ,⟨n,p⟩)

theorem mem_allIntervals (σ π : Pattern) :
    (σ,π) ∈ allIntervals n ↔ π.len = n ∧ σ ≤ π := by
  rw [allIntervals,mem_biUnion]
  constructor
  · rintro ⟨p,_,h⟩
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,(mem_interval.mp ha).2⟩
  obtain ⟨m,p⟩ := π
  rintro ⟨rfl,h⟩
  exact ⟨p,mem_univ _,mem_image.mpr ⟨σ,mem_interval.mpr ⟨empty_le _,h⟩,rfl⟩⟩

theorem intervals_exist (n : ℕ) : (allIntervals n).Nonempty :=
  ⟨(increasing n,increasing n),(mem_allIntervals _ _).mpr ⟨rfl,le_rfl⟩⟩

def gain (W : Pattern → Pattern → ℕ) (n : ℕ) (p : Pattern × Pattern) :=
  ((W p.1 p.2:ℝ)-largest p.1 p.2)/central n

def maximumGain (W : Pattern → Pattern → ℕ) (n : ℕ) :=
  (allIntervals n).sup' (intervals_exist n) (gain W n)

theorem max_witness (W : Pattern → Pattern → ℕ) (n : ℕ) :
    ∃ σ π : Pattern, π.len = n ∧ σ ≤ π ∧
      maximumGain W n = ((W σ π:ℝ)-largest σ π)/central n := by
  obtain ⟨⟨σ,π⟩,m,h⟩ := exists_mem_eq_sup' (intervals_exist n) (gain W n)
  obtain ⟨e,c⟩ := (mem_allIntervals _ _).mp m
  exact ⟨σ,π,e,c,h⟩

theorem gain_le (W : Pattern → Pattern → ℕ) {σ π : Pattern} (len : π.len = n) (h : σ ≤ π) :
    ((W σ π:ℝ)-largest σ π)/central n ≤ maximumGain W n :=
  Finset.le_sup' (gain W n) ((mem_allIntervals _ _).mpr ⟨len,h⟩)

theorem max_limit (W : Pattern → Pattern → ℕ) {σ π : ℕ → Pattern} {u v : ℝ}
    (h : ∀ n, (π n).len = n ∧ σ n ≤ π n)
    (a : Tendsto (fun n => (largest (σ n) (π n):ℝ)/central n) atTop (𝓝 u))
    (b : Tendsto (fun n => (W (σ n) (π n):ℝ)/central n) atTop (𝓝 v))
    (upper : ∀ σ π, σ ≤ π →
      ((W σ π:ℝ)-largest σ π)/central π.len ≤ v-u + error π.len) :
    Tendsto (maximumGain W) atTop (𝓝 (v-u)) := by
  have t := error_limit.const_add (v-u)
  rw [add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (b.sub a) t
  · intro n
    dsimp only
    rw [← sub_div]
    exact gain_le W (h n).1 (h n).2
  intro n
  obtain ⟨x,y,e,s,g⟩ := max_witness W n
  rw [g,← e]
  exact upper _ _ s


theorem unrestricted_gain :
    Tendsto (maximumGain width) atTop (𝓝 (1/exp 1)) := by
  have p : (0:ℝ) < 1/exp 1 := by positivity
  have e : (1:ℝ)/exp 1 < 1 := (div_lt_one (by positivity)).mpr
    (Real.one_lt_exp_iff.mpr one_pos)
  obtain ⟨σ,π,h,a,_,b⟩ := attainment p e
  have eq : 1/exp 1*(1+log (1/(1/exp 1))) - 1/exp 1 = 1/exp 1 := by
    rw [one_div (1/exp 1),one_div,inv_inv,Real.log_exp]
    ring
  have k := max_limit width h a b (by
    intro s t z
    rw [eq]
    exact deficit_bound z)
  rwa [eq] at k

theorem sharp_power {r : ℕ} (h : 2 ≤ r) :
    let c := 1-1/(r:ℝ)
    let u := c^(r-1)
    0 < u ∧ u < 1 ∧
      u*(1+((r:ℝ)-1)*(1-u^(1/((r:ℝ)-1))))-u = c^r := by
  have a : (1:ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have p : 0 < (r:ℝ) := by positivity
  let c := 1-1/(r:ℝ)
  have j : 0 < c := sub_pos.mpr ((div_lt_one p).mpr a)
  have v : c < 1 := sub_lt_self _ (by positivity)
  have f : (c^(r-1))^(1/((r:ℝ)-1)) = c := by
    rw [← Real.rpow_natCast,← Real.rpow_mul j.le,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
      mul_div_cancel₀ _ (sub_pos.mpr a).ne',Real.rpow_one]
  refine ⟨pow_pos j _,pow_lt_one₀ j.le v (by omega : r-1 ≠ 0),?_⟩
  change c^(r-1)*(1+((r:ℝ)-1)*(1-(c^(r-1))^(1/((r:ℝ)-1)))) - c^(r-1) = c^r
  have z : c^r = c^(r-1)*c := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have d : ((r:ℝ)-1)*(1-c) = c := by unfold c; field_simp; ring
  rw [f,d,z]
  ring

theorem restricted_gain {r : ℕ} (h : 2 ≤ r) :
    Tendsto (maximumGain (fun σ π => widthAtMost σ π r))
      atTop (𝓝 ((1-1/(r:ℝ))^r)) := by
  obtain ⟨p,e,eq⟩ := sharp_power h
  obtain ⟨σ,π,g,a,b,_⟩ := attainment p e
  have k := max_limit (fun σ π => widthAtMost σ π r) g a (b r h) (by
    intro s t z
    rw [eq]
    exact restricted_deficit_bound z h)
  rwa [eq] at k

end
end Patterns.Array
