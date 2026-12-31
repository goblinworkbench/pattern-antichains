import PatternAntichains.PaddedMenu

/-! Concatenation of finite intervals. Empty slots do not contribute
coordinates. The sentinel is the first code outside the finite grid. -/
namespace Patterns.Array
open Finset Marked
noncomputable section

structure Ruler where
  stop : ℕ
  len : ℕ → ℕ

def Ruler.start (A : Ruler) (i : ℕ) := ∑ k ∈ range i, A.len k
def Ruler.total (A : Ruler) := A.start A.stop
def Ruler.code (A : Ruler) (x : ℕ) :=
  ((range A.stop).filter fun i => A.start (i+1) ≤ x).card

variable (A : Ruler)

theorem Ruler.step (i) : A.start (i+1) = A.start i + A.len i :=
  sum_range_succ _ _

theorem Ruler.sorted : Monotone A.start :=
  monotone_nat_of_le_succ fun i => by rw [A.step]; omega

theorem Ruler.apart {i j} (h : i < j) : A.start i + A.len i ≤ A.start j :=
  (A.step i).symm.le.trans (A.sorted h)

theorem Ruler.mono : Monotone A.code := by
  intro x y h
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩

theorem Ruler.read {i x} (hi : i < A.stop)
    (lo : A.start i ≤ x) (up : x < A.start i + A.len i) : A.code x = i := by
  unfold Ruler.code
  suffices ((range A.stop).filter fun k => A.start (k+1) ≤ x) = range i by rw [this,card_range]
  ext k
  rw [mem_filter,mem_range,mem_range]
  constructor
  · intro h
    by_contra! bad
    exact up.not_ge ((A.apart (Nat.lt_succ_of_le bad)).trans h.2)
  exact fun h => ⟨h.trans hi,(A.sorted h).trans lo⟩

theorem Ruler.locate {x} (h : x < A.total) :
    A.code x < A.stop ∧ A.start (A.code x) ≤ x ∧
      x < A.start (A.code x) + A.len (A.code x) := by
  suffices ∀ n ≤ A.stop, x < A.start n → ∃ i < n, A.start i ≤ x ∧ x < A.start i + A.len i by
    obtain ⟨i,hi,a,b⟩ := this _ le_rfl h
    rwa [A.read hi a b, and_iff_right hi, and_iff_right a]
  intro n
  induction n with
  | zero => simp [Ruler.start]
  | succ n ih =>
    intro hn hx
    by_cases h' : x < A.start n
    · obtain ⟨i,hi,e⟩ := ih (by omega) h'
      exact ⟨i,by omega,e⟩
    exact ⟨n,by omega,by omega,by rwa [← A.step]⟩

theorem Ruler.bounds {i x} (hi : i < A.stop) :
    A.code x = i ↔ A.start i ≤ x ∧ x < A.start i + A.len i := by
  refine ⟨fun h => ?_,fun h => A.read hi h.1 h.2⟩
  by_cases hx : x < A.total
  · exact h ▸ (A.locate hx).2
  have e : A.code x = A.stop := by
    unfold Ruler.code
    rw [filter_true_of_mem,card_range]
    intro k hk
    exact (A.sorted (mem_range.mp hk)).trans (le_of_not_gt hx)
  omega

theorem Ruler.bound {i x} (hi : i < A.stop) (h : A.code x = i) : x < A.total :=
  ((A.bounds hi).mp h).2.trans_le (A.apart hi)

theorem Ruler.split {s u x : ℕ} (p : 0 < u) (lo : s ≤ x) {n} (hi : x < s + n*u) :
    ∃ i < n, s + i*u ≤ x ∧ x < s + i*u + u := by
  refine ⟨(x-s)/u,(Nat.div_lt_iff_lt_mul p).mpr (by omega),?_,?_⟩
  · have := Nat.div_mul_le_self (x-s) u
    omega
  have k := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self ((x-s)/u))
  rw [Nat.succ_mul] at k
  omega

theorem Ruler.offset {i n u : ℕ} (h : i < n) : i*u + u ≤ n*u := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right u h

end
end Patterns.Array
