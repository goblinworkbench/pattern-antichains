import PatternAntichains.OrdinaryPools

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

open Matching Moment Sites

structure Board (C V : Type) [Fintype C] [Fintype V] (n : ℕ) where
  k : ℕ
  L : ℕ
  size : n = 2^k
  degree : Fintype.card C = 2*k
  big : 20 ≤ n+1
  wide : 4 ≤ L
  hub : C × V

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (P : Board C V n)
local notation "d" => Fintype.card (C × V)

omit [DecidableEq C] [DecidableEq V] in
include P in
theorem Board.pos : 0 < n := by have := P.big; omega

def Board.a (_ : Board C V n) := (d:ℝ)*Fintype.card C/((n:ℝ)+1)^2
def Board.slots (_ : Board C V n) := 2*d-1

def minusCoin (n : ℕ) := (1-1/((n:ℝ)+1)^2)/2

theorem minus_valid (p : 0 < n) : 0 < minusCoin n ∧ minusCoin n < 1 := by
  have r : (1:ℝ) < ((n:ℝ)+1)^2 := by
    have : 0 < (n:ℝ) := by exact_mod_cast p
    nlinarith
  have h : 0 < 1/((n:ℝ)+1)^2 := by positivity
  have g := (div_lt_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mpr
    (by linarith : (1:ℝ) < 1*((n:ℝ)+1)^2)
  unfold minusCoin
  constructor <;> linarith

def Board.circuit (s t : Finset (C × V)) (f : Fin (n+1) → Word l) (u : ∃ i, f i = ∅) :
    Circuit C V (n+1) l where
  A := {
    left := ordinary P.pos s
    right := ordinary P.pos t
    p := minusCoin n
    pos := (minus_valid P.pos).1
    lt := (minus_valid P.pos).2
    degree := Fintype.card_pos_iff.mpr ⟨P.hub.1⟩ }
  L := P.L
  big := P.big
  wide := P.wide
  hub := P.hub
  order := Fintype.equivFin _
  need := f
  free := u

variable {s t : Finset (C × V)} {f : Fin (n+1) → Word l} {u : ∃ i, f i = ∅}

omit [DecidableEq C] [DecidableEq V] in
theorem Board.alpha : (P.circuit s t f u).alpha = P.a := by
  simp [Circuit.alpha,Board.a]

theorem Board.hub_count (A : Word l) :
    ((P.circuit s t f u).pool A |>.labels P.hub).card =
      (univ.filter fun i => f i ∈ A.powerset).card := by
  simp [Circuit.pool,Board.circuit]

theorem Board.tuned {c : ℝ} (p : c*(n+1) ≤ ((univ.filter fun i => f i = ∅).card:ℝ)) :
    Tuned (P.circuit s t f u) c P.k := by
  refine ⟨congrArg (·+1) P.size,P.degree,?_,?_,?_,?_⟩
  · change 2*minusCoin n = _
    unfold minusCoin
    push_cast
    ring
  · intro i
    change n+1 ≤ ((ordinary P.pos s).labels i).card+1
    rw [ordinary_card]
    split <;> omega
  · intro i _
    change n+1 ≤ ((ordinary P.pos t).labels i).card+1
    rw [ordinary_card]
    split <;> omega
  change c*↑(n+1) ≤ (((P.circuit s t f u).pool ∅ |>.labels P.hub).card:ℝ)
  rw [P.hub_count]
  simpa using p

theorem Board.mass (g : t ⊆ univ.erase P.hub) (A : Word l) :
    (P.circuit s t f u).mass A = bulk n P.slots (s.card+t.card) (3*P.a/8) *
      factor (1/n) (univ.filter fun i => f i ∈ A.powerset).card := by
  have e (j) (r : j ≠ P.hub) :
      ((P.circuit s t f u).pool A).labels j = (ordinary P.pos t).labels j := by
    simp [Circuit.pool,Board.circuit,r]
  have q : ((P.circuit s t f u).trial A).fair.q = (1/(n:ℝ))^2 := by
    change (1/2:ℝ)^(Fintype.card C) = _
    rw [P.degree,fair_q P.size]
  rw [Circuit.mass,Model.correctedMass,Model.M₁,q,P.alpha,
    ← P.hub_count (s := s) (t := t) (u := u) A]
  exact ordinary_product P.pos s t _ g _ e _

end
end Patterns.Array
