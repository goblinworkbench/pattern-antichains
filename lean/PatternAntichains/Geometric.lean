import PatternAntichains.PriceMenu

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

/-- Heights increase from q^m to one. The corresponding level weights
are 1, q, ..., q^m. -/
structure Steps where
  q : ℝ
  m : ℕ
  pos : 0 < q
  small : q ≤ 1

variable (S : Steps)
def Steps.h (j : ℕ) := S.q^(S.m-j)
def Steps.u := S.q^S.m
def Steps.z (j : ℕ) := ordinate (S.q^j)
def Steps.jump (j : ℕ) := S.q^j - S.q^(j+1)

theorem Steps.hpos (j : ℕ) : 0 < S.h j := pow_pos S.pos _
theorem Steps.hle (j : ℕ) : S.h j ≤ 1 := pow_le_one₀ S.pos.le S.small
theorem Steps.upos : 0 < S.u := pow_pos S.pos _
theorem Steps.ule : S.u ≤ 1 := pow_le_one₀ S.pos.le S.small

theorem Steps.hm : Monotone S.h :=
  fun _ _ e => pow_le_pow_of_le_one S.pos.le S.small (Nat.sub_le_sub_left e _)

theorem Steps.zm : Monotone S.z :=
  fun _ _ e => (ordinate_le (pow_pos S.pos _) (pow_le_one₀ S.pos.le S.small)
    (pow_pos S.pos _) (pow_le_one₀ S.pos.le S.small)).mpr
      (pow_le_pow_of_le_one S.pos.le S.small e)

theorem Steps.has (a : Word l) : ∃ i, quantile a ≤ S.h i :=
  ⟨S.m,by simpa [Steps.h] using quantile_le_one a⟩

def Steps.bucket (a : Word l) := Nat.find (S.has a)

theorem Steps.first (a : Word l) (j : ℕ) :
    S.bucket a ≤ j ↔ quantile a ≤ S.h j :=
  ⟨fun h => (Nat.find_spec (S.has a)).trans (S.hm h),Nat.find_min' (S.has a)⟩

theorem Steps.last (a : Word l) : S.bucket a ≤ S.m :=
  (S.first a _).mpr (by simpa [Steps.h] using quantile_le_one a)

theorem Steps.height_le (i : ℕ) : S.u ≤ S.h i :=
  (show S.h 0 = S.u by simp [Steps.h,Steps.u]) ▸ S.hm (Nat.zero_le i)

theorem Steps.reached (a : Word l) :
    prices S.u a ≤ S.z (S.bucket a) := by
  let j := S.bucket a
  have g : heightAt S.u a ≤ S.h j := max_le (S.height_le j) ((S.first a j).mp le_rfl)
  have h : 0 < heightAt S.u a := S.upos.trans_le (le_max_left _ _)
  obtain ⟨p,r⟩ := price_range S.upos a
  apply (ordinate_le p r (pow_pos S.pos _) (pow_le_one₀ S.pos.le S.small)).mpr
  apply (le_div_iff₀ h).mpr
  apply (mul_le_mul_of_nonneg_left g (pow_pos S.pos j).le).trans
  rw [Steps.h,← pow_add,Nat.add_sub_of_le (S.last a)]
  exact le_rfl

theorem Steps.ordered {a b : Word l} (e : S.z (S.bucket a) < S.z (S.bucket b)) :
    prices S.u a < prices S.u b := by
  apply lt_of_not_ge
  intro h
  have g := (price_order S.upos b a).mp h
  have f : quantile b ≤ S.h (S.bucket a) :=
    (le_max_right _ _).trans (g.trans (max_le (S.height_le _) ((S.first a _).mp le_rfl)))
  exact e.not_ge (S.zm ((S.first b _).mpr f))

theorem Steps.groups (l : ℕ) :
    (univ.image (fun a : Word l => S.z (S.bucket a))).card ≤ S.m+1 := by
  apply le_trans (b := ((range (S.m+1)).image S.z).card)
  · apply card_le_card
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le (S.last a)))
  exact card_image_le.trans (card_range _).le


end
end Patterns.Array
