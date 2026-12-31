import PatternAntichains.SkewSum
import PatternAntichains.Reserve

/-! Exact padding with a finite sequence of concrete square reserves.
A good choice in each added piece can be peeled in reverse order. -/
namespace Patterns.Reserve
open Finset Marked Skew
noncomputable section

inductive Padding (D : ℕ) (T : Pattern) : Pattern → Type where
  | base : Padding D T T
  | add {π : Pattern} (p : Padding D T π) (M : Finset Cell)
      (outer : border D ⊆ M) (inner : M ⊆ square D)
      (large : D^2 ≤ 2*(top M).len) : Padding D T (skew π (top M))

variable {D : ℕ} {π T : Pattern}

/-- A full square can be used, or an arbitrary allowed size. For odd D
the smallest two-piece size is D²+1, immediately after the largest single. -/
theorem exact_length (T : Pattern) (D n : ℕ) (hd : 20 ≤ D) (hn : D^2 ≤ 2*n) :
    ∃ π, Nonempty (Padding D T π) ∧ π.len = T.len + n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n ≤ D^2
    · obtain ⟨M,bo,ins,e⟩ := piece hn hi
      exact ⟨_,⟨Padding.add .base M bo ins (by rw [e]; exact hn)⟩,
        congrArg (T.len + ·) e⟩
    let m := (D^2+1)/2
    have pos : 0 < D^2 := pow_pos (by omega) _
    have sm : n-m < n := by unfold m; omega
    have h : D^2 ≤ 2*(n-m) := by unfold m; omega
    obtain ⟨π,⟨p⟩,e⟩ := ih (n-m) sm h
    obtain ⟨M,bo,ins,z⟩ := piece (show D^2 ≤ 2*m by unfold m; omega)
      (show m ≤ D^2 by unfold m; omega)
    refine ⟨_,⟨Padding.add p M bo ins (by rw [z]; unfold m; omega)⟩,?_⟩
    change π.len + (top M).len = _
    rw [e,z]
    unfold m
    omega

def Padding.Picks : {π : Pattern} → Padding D T π → Positions T → Positions π → Prop
  | _, .base, X, S => S = X
  | _, .add (π := τ) p M _ _ _, X, S =>
      ∃ U V, p.Picks X U ∧ Good D M V ∧ S = join τ (top M) U V

/-- The original pattern is recovered even when it is skew-decomposable.
All reserve selections agree, so recovering the original set suffices. -/
theorem Padding.peel_all (p : Padding D T π) {X Y : Positions T} {S R : Positions π}
    (hs : p.Picks X S) (hr : p.Picks Y R) (eq : pattern π S = pattern π R) :
    pattern T X = pattern T Y ∧ (X = Y → S = R) := by
  induction p with
  | base =>
    rw [Padding.Picks] at hs hr
    subst S R
    exact ⟨eq,id⟩
  | add p M _ _ _ ih =>
    rw [Padding.Picks] at hs hr
    obtain ⟨U,V,hU,hV,rfl⟩ := hs
    obtain ⟨A,B,hA,hB,rfl⟩ := hr
    obtain ⟨a,b⟩ := peel _ _ hV.linked hB.linked eq
    obtain ⟨c,f⟩ := ih hU hA a
    exact ⟨c,fun e => by rw [f e,hV.recover hB b]⟩

/-- Injectivity on good sets of the initial array extends through
arbitrarily many reserve pieces. -/
theorem Padding.injective (p : Padding D T π) {F : Set (Positions T)}
    (hinj : Set.InjOn (pattern T) F) :
    Set.InjOn (pattern π) {S | ∃ X ∈ F, p.Picks X S} := by
  rintro S ⟨X,hx,hs⟩ R ⟨Y,hy,hr⟩ eq
  obtain ⟨a,b⟩ := p.peel_all hs hr eq
  exact b (hinj hx hy a)

end
end Patterns.Reserve
