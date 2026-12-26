import PatternAntichains.Basic
import Mathlib.Tactic.FinCases

namespace Patterns
open Finset
open scoped Classical
noncomputable section

variable {σ π : Pattern}

theorem level_le_largest (σ π : Pattern) (k : ℕ) :
    (level (interval σ π) k).card ≤ largest σ π := by
  by_cases h : k < π.len + 1
  · exact le_sup (f := fun k => (level (interval σ π) k).card) (mem_range.mpr h)
  have : level (interval σ π) k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro β hb
    obtain ⟨hp,rfl⟩ := mem_filter.mp hb
    exact h (Nat.lt_succ_of_le (length_le (mem_interval.mp hp).2))
  simp [this]

theorem largest_pos (h : σ ≤ π) : 0 < largest σ π :=
  by
    refine lt_of_lt_of_le ?_ (level_le_largest σ π π.len)
    exact card_pos.mpr ⟨π,mem_filter.mpr ⟨mem_interval.mpr ⟨h,le_rfl⟩,rfl⟩⟩

theorem largest_le_oneWidth (σ π : Pattern) : largest σ π ≤ widthAtMost σ π 1 := by
  apply Finset.sup_le
  intro k _
  apply le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),level_anti _ _,?_⟩
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem oneWidth_eq (σ π : Pattern) : widthAtMost σ π 1 = largest σ π := by
  refine le_antisymm ?_ (largest_le_oneWidth σ π)
  apply Finset.sup_le
  intro A hA
  obtain ⟨ha,_,hl⟩ := mem_filter.mp hA
  rcases A.eq_empty_or_nonempty with rfl|⟨β,hβ⟩
  · simp
  refine le_trans (card_le_card ?_) (level_le_largest σ π β.len)
  intro γ hγ
  exact mem_filter.mpr ⟨mem_powerset.mp ha hγ,card_le_one.mp hl _
    (mem_image_of_mem _ hγ) _ (mem_image_of_mem _ hβ)⟩

theorem largest_le_width (σ π : Pattern) : largest σ π ≤ width σ π := by
  apply Finset.sup_le
  intro k _
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),level_anti _ _⟩)

theorem sub_increasing {n : ℕ} (h : σ ≤ increasing n) : σ = increasing σ.len := by
  obtain ⟨f,hf,hp⟩ := h
  exact eq_of_length (β := increasing σ.len) ⟨id,strictMono_id,fun i j =>
    (hp i j).trans hf.lt_iff_lt⟩ rfl

theorem increasing_le {n m : ℕ} (h : n ≤ m) : increasing n ≤ increasing m :=
  ⟨Fin.castLE h,Fin.strictMono_castLE h,fun _ _ => Iff.rfl⟩

theorem increasing_width (n : ℕ) : width (increasing 0) (increasing n) = 1 := by
  refine le_antisymm ?_ ((largest_pos (empty_le _)).trans_le (largest_le_width _ _))
  apply Finset.sup_le
  intro A hA
  obtain ⟨ha,han⟩ := mem_filter.mp hA
  have ht := mem_powerset.mp ha
  apply card_le_one.mpr
  intro a ha b hb
  have ha' := sub_increasing (mem_interval.mp (ht ha)).2
  have hb' := sub_increasing (mem_interval.mp (ht hb)).2
  rcases le_total a.len b.len with h|h
  · exact han.eq ha hb (ha'.symm ▸ hb'.symm ▸ increasing_le h)
  · exact (han.eq hb ha (hb'.symm ▸ ha'.symm ▸ increasing_le h)).symm

def p213 : Pattern := ⟨3, Equiv.swap 0 1⟩
def p21 : Pattern := ⟨2, Equiv.swap 0 1⟩

theorem two_pairs : (level (interval (increasing 0) p213) 2).card = 2 := by
  have up : increasing 2 ≤ p213 := by
    refine ⟨Fin.succ,Fin.strictMono_succ,?_⟩
    change ∀ i j : Fin 2, i < j ↔ Equiv.swap (0 : Fin 3) 1 i.succ < Equiv.swap 0 1 j.succ
    decide +kernel
  have down : p21 ≤ p213 := by
    refine ⟨Fin.castSucc,Fin.strictMono_castSucc,?_⟩
    change ∀ i j : Fin 2, Equiv.swap (0 : Fin 2) 1 i < Equiv.swap 0 1 j ↔
      Equiv.swap (0 : Fin 3) 1 i.castSucc < Equiv.swap 0 1 j.castSucc
    decide +kernel
  have neq : p21 ≠ increasing 2 := by
    intro he
    unfold p21 increasing at he
    have he' := (Pattern.mk.inj he).2
    have he'' : Equiv.swap (0 : Fin 2) 1 = Equiv.refl _ := eq_of_heq he'
    exact absurd (congrArg (fun p : Equiv.Perm (Fin 2) => p 0) he'') (by decide)
  have he : level (interval (increasing 0) p213) 2 = {p21,increasing 2} := by
    apply Subset.antisymm
    · intro b hb
      have hn := (mem_filter.mp hb).2
      obtain ⟨k,p⟩ := b
      change k = 2 at hn
      subst k
      have hall : (univ : Finset (Equiv.Perm (Fin 2))) = {Equiv.swap 0 1,Equiv.refl _} := by
        symm
        apply eq_of_subset_of_card_le (subset_univ _)
        have hne : Equiv.swap (0 : Fin 2) 1 ≠ Equiv.refl _ :=
          fun h => neq (congrArg (Pattern.mk 2) h)
        rw [card_univ,Fintype.card_perm,Fintype.card_fin,card_pair hne]
        decide
      have hp := mem_univ p
      rw [hall,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp [p21,increasing]
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_interval.mpr ⟨empty_le _,down⟩,rfl⟩,
        mem_filter.mpr ⟨mem_interval.mpr ⟨empty_le _,up⟩,rfl⟩⟩
  rw [he,card_pair neq]
