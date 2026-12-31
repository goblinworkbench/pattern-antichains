import PatternAntichains.Pairs
import PatternAntichains.Sites

/-! The exact finite second-moment expansion for a fixed graph. No
asymptotics and no assumptions on the sizes of the agreement sets. -/
namespace Patterns.Moment
open Finset Agreement Sites
open scoped Classical
noncomputable section

variable {Ω I : Type*}

def number (A : Finset I) (ok : Ω → I → Prop) (t : Ω) : ℝ :=
  ((A.filter (ok t)).card : ℝ)

def pairMass (S : Finset Ω) (w : Ω → ℝ) (ok : Ω → I → Prop) (i j : I) :=
  ∑ t ∈ S with ok t i ∧ ok t j, w t

/-- The diagonal is precisely the first moment. Off-diagonal pairs are ordered. -/
theorem second [DecidableEq I] (A : Finset I) (S : Finset Ω) (w : Ω → ℝ)
    (ok : Ω → I → Prop) :
    (∑ t ∈ S, w t * (number A ok t)^2) = (∑ t ∈ S, w t * number A ok t) +
      ∑ i ∈ A, ∑ j ∈ A.erase i, pairMass S w ok i j := by
  have num (t) : number A ok t = ∑ i ∈ A, if ok t i then (1 : ℝ) else 0 := by
    rw [number, sum_boole]
  have cross (i j) : pairMass S w ok i j =
      ∑ t ∈ S, w t * ((if ok t i then 1 else 0) * (if ok t j then 1 else 0)) := by
    rw [pairMass, sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases a : ok t i <;> by_cases b : ok t j <;> simp [a, b]
  have diag : (∑ i ∈ A, pairMass S w ok i i) = ∑ t ∈ S, w t * number A ok t := by
    simp_rw [cross]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [num, mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [← diag, ← sum_add_distrib]
  have peel (i) (hi : i ∈ A) := add_sum_erase A (pairMass S w ok i) hi
  rw [sum_congr rfl peel]
  simp_rw [cross]
  rw [sum_comm]
  simp_rw [sum_comm (s := A) (t := S)]
  apply sum_congr rfl
  intro t _
  rw [num, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]

variable {L R : Type} [DecidableEq L] [DecidableEq R]

abbrev Assignment (L R : Type) := (L → ℕ) × (R → ℕ)
abbrev Table (L R : Type) := Finset (Site L R ℕ)

/-- Use the same table system as the small-component exclusion. -/
def system (P : TableSystem L R) (E : Finset (L × R)) (t : Table L R) : TableSystem L R :=
  { P with edge := fun i j => (i,j) ∈ E
           site := fun i j a b => ((i,j),a,b) ∈ t }

def canon (P : TableSystem L R) (E : Finset (L × R)) (t : Table L R) (x : Assignment L R) :=
  (system P E t).Canonical x.1 x.2

variable (P : TableSystem L R) (E : Finset (L × R)) (s : Table L R)

theorem forces_solution {t : Table L R} {x : Assignment L R} (h : canon P E t x) :
    used E x.1 x.2 ⊆ t := by
  intro z hz
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hz
  exact h.valid.2.2 i j hij

def siteWeight (s : Table L R) (p : ℝ) := mass s (fun _ => p)

/-- Conditional probability that both solutions are canonical. -/
def conditional (p : ℝ) (x u : Assignment L R) :=
  (∑ t ∈ s.powerset with (used E x.1 x.2 ⊆ t ∧ used E u.1 u.2 ⊆ t) ∧
    (canon P E t x ∧ canon P E t u), siteWeight s p t) /
  (∑ t ∈ s.powerset with used E x.1 x.2 ⊆ t ∧ used E u.1 u.2 ⊆ t, siteWeight s p t)

/-- Step 0, term by term. B supplies the single-line factors and M the
normalizer M₁. This identity holds for any positive B and M. -/
theorem reweight {p M : ℝ} (hp : 0 < p) (hM : 0 < M) (B : Assignment L R → ℝ)
    (x u : Assignment L R) (hx : used E x.1 x.2 ⊆ s) (hu : used E u.1 u.2 ⊆ s)
    (bx : 0 < B x) (bu : 0 < B u) :
    pairMass s.powerset (siteWeight s p) (canon P E) x u =
      M^2 * ((p^E.card * B x / M) * (p^E.card * B u / M)) *
      (p⁻¹ ^ (internal E x.1 x.2 u.1 u.2).card) * (conditional P E s p x u / (B x * B u)) := by
  have joint : conditional P E s p x u =
      pairMass s.powerset (siteWeight s p) (canon P E) x u /
        p^(2*E.card-(internal E x.1 x.2 u.1 u.2).card) := by
    unfold conditional
    rw [show (∑ t ∈ s.powerset with used E x.1 x.2 ⊆ t ∧ used E u.1 u.2 ⊆ t,
        siteWeight s p t) = _ from both_solve E x.1 x.2 u.1 u.2 p hx hu]
    congr 1
    apply sum_congr _ fun _ _ => rfl
    ext t
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h.2,
      fun h => ⟨⟨forces_solution P E h.1, forces_solution P E h.2⟩, h⟩⟩
  have le : (internal E x.1 x.2 u.1 u.2).card ≤ 2*E.card := by
    have : (internal E x.1 x.2 u.1 u.2).card ≤ E.card := card_filter_le _ _
    omega
  rw [joint, pow_sub₀ _ hp.ne' le, two_mul, pow_add, inv_pow]
  field_simp

/-- Exact expansion on any finite list of distinct assignments whose
required sites belong to the sampled table. -/
theorem canonical_second {p M : ℝ} (hp : 0 < p) (hM : 0 < M)
    (A : Finset (Assignment L R)) (B : Assignment L R → ℝ)
    (hs : ∀ x ∈ A, used E x.1 x.2 ⊆ s) (hb : ∀ x ∈ A, 0 < B x) :
    (∑ t ∈ s.powerset, siteWeight s p t * (number A (canon P E) t)^2) =
      (∑ t ∈ s.powerset, siteWeight s p t * number A (canon P E) t) +
      ∑ x ∈ A, ∑ u ∈ A.erase x,
        M^2 * ((p^E.card * B x / M) * (p^E.card * B u / M)) *
        (p⁻¹ ^ (internal E x.1 x.2 u.1 u.2).card) * (conditional P E s p x u / (B x * B u)) := by
  rw [second]
  congr 1
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro u hu
  have hu' := (mem_erase.mp hu).2
  exact reweight P E s hp hM B x u (hs x hx) (hs u hu') (hb x hx) (hb u hu')

end
end Patterns.Moment
