import PatternAntichains.Limits

/-! Finite parts of the threshold construction. No probability or existence
of a suitable marked array is assumed in the upper bounds. -/
namespace Patterns
open Finset
open Real (exp log)
open scoped Classical
noncomputable section
variable {l : ℕ}

abbrev Word (l : ℕ) := Finset (Fin l)

/-- A label in class I requires all bits of I to be switched on. A gate at
zero is compatible exactly when its index is outside I. -/
def compatible (I A : Word l) : Prop :=
  ∃ G : Word l, G ⊆ A ∧ ∀ i : Fin l, i ∈ G ∨ i ∉ I

theorem gate_iff (I A : Word l) : compatible I A ↔ I ⊆ A := by
  constructor
  · rintro ⟨G,hg,h⟩ i hi
    exact hg ((h i).resolve_right (not_not.mpr hi))
  · intro h
    exact ⟨A,Subset.rfl,fun i => or_iff_not_imp_right.mpr (fun hi => h (not_not.mp hi))⟩

/-- Local coordinates for one gate in a covered target. Rows 0,1 are
label zero. Rows 2,3 are label one. Tie values increase between labels. -/
structure GateBand (π : Pattern) (bit : Prop) where
  row : Fin π.len → ℕ
  tie : Finset (Fin π.len)
  bounded : ∀ i ∈ tie, row i < 4
  ordered : ∀ i ∈ tie, ∀ j ∈ tie, i < j → row i ≤ row j
  labels : ∀ i ∈ tie, ∀ j ∈ tie, row i / 2 < row j / 2 → π.perm i < π.perm j
  distinguished : ∀ i ∈ tie, row i = 2 → bit

/-- The core lies in a later column band than the first tie. Reading
decreases across a row, so the core cannot be on the first tie's row. -/
structure GateTriple {π : Pattern} {bit : Prop} (G : GateBand π bit) where
  first : Fin π.len
  core : Fin π.len
  last : Fin π.len
  left : first < core
  right : core < last
  firstTie : first ∈ G.tie
  lastTie : last ∈ G.tie
  fall : π.perm last < π.perm first
  rise : π.perm first < π.perm core
  sameRow : G.row first = G.row core → π.perm core < π.perm first
  rows : G.row first ≤ G.row core ∧ G.row core ≤ G.row last

private theorem tie_rows {π : Pattern} {bit : Prop} {G : GateBand π bit}
    (x : GateTriple G) :
    (G.row x.first = 0 ∧ G.row x.last = 1) ∨
    (G.row x.first = 2 ∧ G.row x.last = 3) := by
  have ha := x.rows
  have hb := G.bounded _ x.lastTie
  have hc : G.row x.first ≠ G.row x.core := fun h => x.rise.not_gt (x.sameRow h)
  have hd := mt (G.labels _ x.firstTie _ x.lastTie) x.fall.not_gt
  omega

theorem gate_forced {π : Pattern} {bit : Prop} {G : GateBand π bit}
    (x y : GateTriple G) (hxy : x.last < y.first) : bit := by
  have he := G.ordered _ x.lastTie _ y.firstTie hxy
  have hx := tie_rows x
  have hy := tie_rows y
  exact G.distinguished _ y.firstTie (by omega)

def shifted (t : Word l → ℝ) (s : ℝ) (A : Word l) :=
  -log (∑ I ∈ A.powerset, exp (-(s * t I))) / s

/-- The loss in the threshold from making all subwords available. -/
theorem shift_bound {t : Word l → ℝ} (ht : Antitone t) {s : ℝ} (hs : 0 < s)
    (A : Word l) : t A - l * log 2 / s ≤ shifted t s A ∧ shifted t s A ≤ t A := by
  let f := fun I => exp (-(s * t I))
  have hlo : f A ≤ ∑ I ∈ A.powerset, f I :=
    single_le_sum (f := f) (fun I _ => (Real.exp_pos _).le) (mem_powerset_self _)
  have hhi : ∑ I ∈ A.powerset, f I ≤ (2 : ℝ)^l * f A := by
    apply le_trans (sum_le_card_nsmul _ _ (f A) ?_)
    · rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      have hc : A.card ≤ l := by simpa using card_le_univ A
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (Real.exp_pos _).le
    intro I hI
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (ht (mem_powerset.mp hI)) hs.le))
  have ha : 0 < f A := Real.exp_pos _
  have ha' := Real.log_le_log ha hlo
  have hb' := Real.log_le_log (ha.trans_le hlo) hhi
  rw [Real.log_mul (by positivity) ha.ne',Real.log_pow] at hb'
  have hfa : log (f A) = -(s*t A) := Real.log_exp _
  change t A - l * log 2 / s ≤ -log (∑ I ∈ A.powerset, f I) / s ∧
    -log (∑ I ∈ A.powerset, f I) / s ≤ t A
  constructor
  · rw [le_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
    linarith
  · rw [div_le_iff₀ hs]
    linarith

variable {σ π : Pattern} {r : ℕ}

/-- Groups with strictly increasing thresholds in increasing length order
produce an antichain. Distinct decoding and bit monotonicity are hypotheses. -/
theorem selector (S : Finset (Positions π)) (bits : Positions π → Word l)
    (t : Word l → ℝ) (ht : Antitone t)
    (good : ∀ s ∈ S, σ ≤ pattern π s)
    (decode : Set.InjOn (pattern π) ↑S)
    (mono : ∀ s ∈ S, ∀ u ∈ S, pattern π s ≤ pattern π u → bits s ⊆ bits u)
    (groups : ∀ s ∈ S, ∀ u ∈ S, s.card < u.card → t (bits s) < t (bits u))
    (few : (S.image card).card ≤ r) :
    Anti (S.image (pattern π)) ∧ S.card ≤ widthAtMost σ π r := by
  have han : Anti (S.image (pattern π)) := by
    intro a ha b hb hne hab
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hl := (length_le hab).lt_of_ne (fun h => hne (eq_of_length hab h))
    exact (groups s hs u hu hl).not_ge (ht (mono _ hs _ hu hab))
  refine ⟨han,?_⟩
  rw [← card_image_iff.mpr decode]
  apply le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,han,?_⟩
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    exact mem_interval.mpr ⟨good _ hs,pattern_le _ _⟩
  · simpa [lengths,image_image,Function.comp_def] using few
