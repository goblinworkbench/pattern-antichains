import PatternAntichains
/-! A restatement for readers who don't want to trust the definitions.
The first part says what `width`, `widthAtMost` and `largest` mean. Each is an upper
bound for the sizes it should bound, and one of them reaches it. The second part
writes the bounds with `central`, `fraction` and `error` spelled out. -/
open Patterns

theorem le_spec (σ π : Pattern) : σ ≤ π ↔ ∃ f : Fin σ.len → Fin π.len,
    StrictMono f ∧ ∀ i j, σ.perm i < σ.perm j ↔ π.perm (f i) < π.perm (f j) := Iff.rfl

def Free (A : Finset Pattern) := ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b
def Inside (σ π : Pattern) (A : Finset Pattern) := ∀ a ∈ A, σ ≤ a ∧ a ≤ π

theorem free_iff (A : Finset Pattern) : Free A ↔ Anti A := by
  constructor
  · intro h a ha b hb hne hab; exact hne (h a ha b hb hab)
  · intro h a ha b hb hab; by_contra hne; exact h ha hb hne hab

theorem width_upper {σ π : Pattern} {A : Finset Pattern} (h : Inside σ π A) (f : Free A) :
    A.card ≤ width σ π := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun a ha => mem_interval.mpr (h a ha), (free_iff A).mp f⟩)

theorem width_attained (σ π : Pattern) : ∃ A, Inside σ π A ∧ Free A ∧ A.card = width σ π := by
  classical
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup
    ((interval σ π).powerset.filter Anti) ⟨∅, by simp [Anti]⟩ Finset.card
  obtain ⟨h, k⟩ := Finset.mem_filter.mp hA
  exact ⟨A, fun a ha => mem_interval.mp (Finset.mem_powerset.mp h ha), (free_iff A).mpr k, he.symm⟩

theorem restricted_attained (σ π : Pattern) (r : ℕ) : ∃ A, Inside σ π A ∧ Free A ∧
    (A.image Pattern.len).card ≤ r ∧ A.card = widthAtMost σ π r := by
  classical
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup
    ((interval σ π).powerset.filter fun A => Anti A ∧ (lengths A).card ≤ r)
    ⟨∅, by simp [Anti, lengths]⟩ Finset.card
  obtain ⟨h, k, l⟩ := Finset.mem_filter.mp hA
  exact ⟨A, fun a ha => mem_interval.mp (Finset.mem_powerset.mp h ha), (free_iff A).mpr k, l, he.symm⟩

theorem restricted_upper {σ π : Pattern} {r : ℕ} {A : Finset Pattern} (h : Inside σ π A)
    (f : Free A) (l : (A.image Pattern.len).card ≤ r) : A.card ≤ widthAtMost σ π r := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun a ha => mem_interval.mpr (h a ha), (free_iff A).mp f, l⟩)

/-- `largest` is the size of some level, and no level is larger. A level is any
finite set of patterns in the interval, all of one length. -/
theorem largest_upper {σ π : Pattern} {k : ℕ} {A : Finset Pattern} (h : Inside σ π A)
    (l : ∀ a ∈ A, a.len = k) : A.card ≤ largest σ π := by
  classical
  by_cases e : A = ∅
  · simp [e]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr e
  have hk : k ≤ π.len := l a ha ▸ length_le (h a ha).2
  refine le_trans (Finset.card_le_card ?_)
    (Finset.le_sup (f := fun k => (level (interval σ π) k).card) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk)))
  exact fun b hb => Finset.mem_filter.mpr ⟨mem_interval.mpr (h b hb), l b hb⟩

theorem largest_attained (σ π : Pattern) : ∃ k, ∃ A, Inside σ π A ∧
    (∀ a ∈ A, a.len = k) ∧ A.card = largest σ π := by
  classical
  obtain ⟨k, _, he⟩ := Finset.exists_mem_eq_sup (Finset.range (π.len + 1)) ⟨0, by simp⟩
    (fun k => (level (interval σ π) k).card)
  exact ⟨k, level (interval σ π) k, fun a ha => mem_interval.mp (Finset.mem_filter.mp ha).1,
    fun a ha => (Finset.mem_filter.mp ha).2, he.symm⟩

theorem gain_written_out {σ π : Pattern} (hs : σ ≤ π) :
    ((width σ π : ℝ) - largest σ π) / (π.len.choose (π.len/2) : ℕ) ≤ 1 / Real.exp 1 +
      2^(π.len+1) / (((π.len : ℝ)+1) * (π.len.choose (π.len/2) : ℕ)) := finite_gain hs

theorem width_written_out {σ π : Pattern} (hs : σ ≤ π) :
    let B : ℝ := (π.len.choose (π.len/2) : ℕ)
    let a : ℝ := (largest σ π : ℝ) / B
    (width σ π : ℝ) / B ≤ a * (1 + Real.log (1/a)) + 2^(π.len+1) / (((π.len : ℝ)+1) * B) :=
  finite_width hs

theorem restricted_written_out {σ π : Pattern} (hs : σ ≤ π) {r : ℕ} (hr : 2 ≤ r) :
    let B : ℝ := (π.len.choose (π.len/2) : ℕ)
    let a : ℝ := (largest σ π : ℝ) / B
    (widthAtMost σ π r : ℝ) / B ≤ a * (1 + ((r:ℝ)-1) * (1 - a ^ (1/((r:ℝ)-1))))
      + 2^(π.len+1) / (((π.len : ℝ)+1) * B) := finite_restricted hs hr

#print axioms width_attained
#print axioms restricted_attained
#print axioms largest_attained
#print axioms gain_written_out
#print axioms width_written_out
#print axioms restricted_written_out

open Filter
open scoped Topology

-- Re-state the limits directly using the original combinatorial functions.
example (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    ∃ σ π : ℕ → Pattern, (∀ n, (π n).len = n ∧ σ n ≤ π n) ∧
      Tendsto (fun n => (largest (σ n) (π n):ℝ)/(n.choose (n/2):ℝ)) atTop (𝓝 a) ∧
      (∀ r : ℕ, 2 ≤ r → Tendsto
        (fun n => (widthAtMost (σ n) (π n) r:ℝ)/(n.choose (n/2):ℝ))
        atTop (𝓝 (a*(1+((r:ℝ)-1)*(1-a^(1/((r:ℝ)-1))))))) ∧
      Tendsto (fun n => (width (σ n) (π n):ℝ)/(n.choose (n/2):ℝ)) atTop
        (𝓝 (a*(1+Real.log (1/a)))) := Patterns.attainment ha hb

-- Verify that the quantity in the second statement really is maximized.
example (n : ℕ) (W : Pattern → Pattern → ℕ) :
    ∃ σ π : Pattern, π.len = n ∧ σ ≤ π ∧
      Patterns.Array.maximumGain W n = ((W σ π:ℝ)-largest σ π)/(n.choose (n/2):ℝ) ∧
      ∀ s t : Pattern, t.len = n → s ≤ t →
        ((W s t:ℝ)-largest s t)/(n.choose (n/2):ℝ) ≤ Patterns.Array.maximumGain W n := by
  obtain ⟨σ,π,len,h,m⟩ := Patterns.Array.max_witness W n
  exact ⟨σ,π,len,h,m,fun _ _ u v => Patterns.Array.gain_le W u v⟩
