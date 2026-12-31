import PatternAntichains.JointMenu

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

open Filter Topology Trial
open Real (log exp sqrt)
variable {n k m l : ℕ}

def sortKey (a : Word l) := toLex (l-a.card, ((Fintype.equivFin (Word l)) a).val)

theorem key_inj : Function.Injective (sortKey (l := l)) := by
  intro a b h
  exact (Fintype.equivFin (Word l)).injective (Fin.ext (congrArg Prod.snd (toLex.injective h)))

def wordIndex (l : ℕ) : Word l ≃ Fin (2^l) :=
  let s := (univ : Finset (Word l)).image sortKey
  let e : Word l ≃ s := Equiv.ofBijective
    (fun a => ⟨sortKey a,mem_image_of_mem _ (mem_univ a)⟩) (by
      constructor
      · exact fun _ _ h => key_inj (congrArg Subtype.val h)
      rintro ⟨y,hy⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact ⟨a,rfl⟩)
  e.trans (s.orderIsoOfFin (by simp [s,card_image_of_injective _ key_inj,
    Fintype.card_finset])).symm.toEquiv

theorem index_anti : Antitone (wordIndex l) := by
  intro a b h
  rcases eq_or_ne a b with rfl|ne
  · exact le_rfl
  have d : a.card < b.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
  have g := (card_le_univ b).trans_eq (Fintype.card_fin _)
  have p : sortKey b < sortKey a := Prod.Lex.left _ _ (by
    omega)
  have t : (univ.image (sortKey (l := l))).card = 2^l := by
    simp [card_image_of_injective _ key_inj,Fintype.card_finset]
  exact (((univ.image sortKey).orderIsoOfFin t).symm.lt_iff_lt.mpr
    (show (⟨sortKey b,mem_image_of_mem _ (mem_univ b)⟩ : ↥(univ.image sortKey)) <
      ⟨sortKey a,mem_image_of_mem _ (mem_univ a)⟩ from p)).le

def quantile (a : Word l) := ((wordIndex l a).val+1:ℝ)/2^l

theorem quantile_anti : Antitone (quantile (l := l)) := by
  intro a b h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (Nat.cast_le.mpr (index_anti h)) le_rfl

def bottomPart (l : ℕ) (u : ℝ) := univ.filter fun a : Word l => quantile a ≤ u

theorem quantile_count {u : ℝ} (p : 0 ≤ u) (h : u ≤ 1) :
    (bottomPart l u).card = ⌊u*2^l⌋₊ := by
  let f (a : Word l) := (wordIndex l a).val
  have j : Function.Injective f := Fin.val_injective.comp (wordIndex l).injective
  have g (a : Word l) : quantile a ≤ u ↔ f a < ⌊u*2^l⌋₊ := by
    rw [quantile,div_le_iff₀ (by positivity),← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
    simp [f]
  have e : (bottomPart l u).image f = range ⌊u*2^l⌋₊ := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (g a).mp (mem_filter.mp ha).2
    intro t
    have y : ⌊u*2^l⌋₊ ≤ 2^l := by
      have e := (Nat.floor_le (by positivity : 0 ≤ u*2^l)).trans
        (mul_le_of_le_one_left (by positivity) h)
      exact_mod_cast e
    obtain ⟨a,ha⟩ := (wordIndex l).surjective ⟨i,t.trans_le y⟩
    have r : f a = i := congrArg Fin.val ha
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(g a).mpr (r.symm ▸ t)⟩,r⟩
  rw [← card_image_of_injective _ j,e,card_range]


theorem quantile_le_one (a : Word l) : quantile a ≤ 1 := by
  rw [quantile,div_le_one (by positivity)]
  exact_mod_cast (show (wordIndex l a).val+1 ≤ 2^l from (wordIndex l a).isLt)

theorem bottom_weights (l : ℕ) {u : ℝ} (p : 0 ≤ u) (h : u ≤ 1) :
    u-(1/2:ℝ)^l ≤ (bottomPart l u).card * (1/2:ℝ)^l ∧
    (bottomPart l u).card * (1/2:ℝ)^l ≤ u := by
  rw [quantile_count p h,div_pow,one_pow,← mul_div_assoc,mul_one]
  have t := Nat.lt_floor_add_one (u*2^l)
  have j := Nat.floor_le (by positivity : 0 ≤ u*2^l)
  constructor
  · field_simp
    linarith
  exact (div_le_iff₀ (by positivity)).mpr j

end
end Patterns.Array
