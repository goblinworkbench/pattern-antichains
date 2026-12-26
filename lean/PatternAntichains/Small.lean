import PatternAntichains.Checks

namespace Patterns
open Finset
open scoped Classical
noncomputable section

private theorem short_le {a b : Pattern} (ha : a.len ≤ 1) (hb : a.len ≤ b.len) : a ≤ b := by
  refine ⟨Fin.castLE hb,Fin.strictMono_castLE hb,?_⟩
  intro i j
  have he : i = j := Fin.ext (by omega)
  subst j
  simp

private theorem comparable (a b : Pattern) (ha : a ≤ p213) (hb : b ≤ p213)
    (hne : a.len ≠ 2) : a ≤ b ∨ b ≤ a := by
  have h1 : a.len ≤ 3 := length_le ha
  rcases le_or_gt a.len 1 with h|h
  · rcases le_total a.len b.len with h'|h'
    · exact .inl (short_le h h')
    · exact .inr (short_le (h'.trans h) h')
  · have ht : a = p213 := eq_of_length ha (by change a.len = 3; omega)
    exact .inr (ht.symm ▸ hb)

theorem example_213 :
    largest (increasing 0) p213 = 2 ∧ width (increasing 0) p213 = 2 := by
  have hl : 2 ≤ largest (increasing 0) p213 := two_pairs ▸ level_le_largest (increasing 0) p213 2
  have hw : width (increasing 0) p213 ≤ 2 := by
    apply Finset.sup_le
    intro A hA
    obtain ⟨hs,han⟩ := mem_filter.mp hA
    have sub := mem_powerset.mp hs
    by_cases h : A ⊆ level (interval (increasing 0) p213) 2
    · exact (card_le_card h).trans_eq two_pairs
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr h
    obtain ⟨ha,hne⟩ := mem_sdiff.mp ha
    have hlen : a.len ≠ 2 := fun he => hne (mem_filter.mpr ⟨sub ha,he⟩)
    have he : ∀ b ∈ A, a = b := by
      intro b hb
      rcases comparable a b (mem_interval.mp (sub ha)).2 (mem_interval.mp (sub hb)).2 hlen with h|h
      · exact han.eq ha hb h
      · exact (han.eq hb ha h).symm
    exact (card_le_one.mpr fun b hb c hc => (he b hb).symm.trans (he c hc)).trans (by decide)
  have hh := largest_le_width (increasing 0) p213
  exact ⟨le_antisymm (hh.trans hw) hl,le_antisymm hw (hl.trans hh)⟩
