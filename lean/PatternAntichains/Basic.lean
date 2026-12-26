import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Antichain
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-! Classical permutation patterns. The empty permutation has length zero. -/
namespace Patterns
open Finset
open scoped Classical
noncomputable section

structure Pattern where
  len : ℕ
  perm : Equiv.Perm (Fin len)

abbrev Positions (π : Pattern) := Finset (Fin π.len)

variable {π α β : Pattern}

def Matches (π β : Pattern) (f : Fin β.len → Fin π.len) : Prop :=
  StrictMono f ∧ ∀ i j, β.perm i < β.perm j ↔ π.perm (f i) < π.perm (f j)

def Contains (α π : Pattern) : Prop := ∃ f, Matches π α f

instance : LE Pattern := ⟨Contains⟩

theorem length_le (h : α ≤ β) : α.len ≤ β.len := by
  obtain ⟨f, hf, _⟩ := h
  simpa using Fintype.card_le_of_injective f hf.injective

private theorem mono_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id :=
  (orderEmbOfFin_unique (s := univ) (by simp) (fun _ => mem_univ _) hf).trans
    (orderEmbOfFin_unique _ (fun _ => mem_univ _) strictMono_id).symm

private theorem perm_eq {n : ℕ} (p q : Equiv.Perm (Fin n))
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  have hm : StrictMono (fun i => q (p.symm i)) := by
    intro i j hij
    exact (h _ _).mp (by simpa)
  apply Equiv.ext
  intro i
  simpa using (congrFun (mono_id hm) (p i)).symm

theorem eq_of_length (h : α ≤ β) (he : α.len = β.len) : α = β := by
  obtain ⟨n,p⟩ := α
  obtain ⟨m,q⟩ := β
  change n = m at he
  subst m
  obtain ⟨f,hf,hp⟩ := h
  rw [mono_id hf] at hp
  exact congrArg (Pattern.mk n) (perm_eq p q hp)

instance : PartialOrder Pattern where
  le_refl _ := ⟨id,strictMono_id,fun _ _ => Iff.rfl⟩
  le_trans _ _ _ := by
    rintro ⟨f,hf,h⟩ ⟨g,hg,k⟩
    exact ⟨g ∘ f,hg.comp hf,fun i j => (h i j).trans (k _ _)⟩
  le_antisymm _ _ h k := eq_of_length h (le_antisymm (length_le h) (length_le k))

def increasing (n : ℕ) : Pattern := ⟨n,Equiv.refl _⟩

theorem empty_le (π : Pattern) : increasing 0 ≤ π :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private def values (π : Pattern) (S : Positions π) : S ≃ (S.image π.perm : Finset _) :=
  Equiv.ofBijective (fun i => ⟨π.perm i, mem_image_of_mem _ i.property⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (π.perm.injective (congrArg Subtype.val h))
    · rintro ⟨v,hv⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact ⟨⟨i,hi⟩, rfl⟩)

def pattern (π : Pattern) (S : Positions π) : Pattern :=
  ⟨S.card, (S.orderIsoOfFin rfl).toEquiv.trans ((values π S).trans
    ((S.image π.perm).orderIsoOfFin (card_image_of_injective S π.perm.injective)).symm.toEquiv)⟩

@[simp] theorem pattern_len (S : Positions π) : (pattern π S).len = S.card := rfl

theorem matches_pattern (π : Pattern) (S : Positions π) :
    Matches π (pattern π S) (S.orderEmbOfFin rfl) := by
  refine ⟨(S.orderEmbOfFin rfl).strictMono, fun i j => ?_⟩
  exact ((S.image π.perm).orderIsoOfFin
    (card_image_of_injective S π.perm.injective)).symm.lt_iff_lt

theorem matched_eq {S : Positions π} {f : Fin β.len → Fin π.len}
    (h : Matches π β f) (hm : ∀ i, f i ∈ S) (hc : S.card = β.len) :
    pattern π S = β := by
  obtain ⟨k,p⟩ := β
  change S.card = k at hc
  subst k
  obtain ⟨hf,hp⟩ := h
  rw [orderEmbOfFin_unique rfl hm hf] at hp
  exact congrArg (Pattern.mk S.card) (perm_eq _ p fun i j =>
    ((matches_pattern π S).2 i j).trans (hp i j).symm)

theorem pattern_le (π : Pattern) (S : Positions π) : pattern π S ≤ π :=
  ⟨_, matches_pattern π S⟩

theorem pattern_mono {S T : Positions π} (h : S ⊆ T) : pattern π S ≤ pattern π T := by
  let f : Fin S.card → T := fun i => ⟨S.orderEmbOfFin rfl i,h (orderEmbOfFin_mem _ _ _)⟩
  have hf : StrictMono f := fun _ _ hij => (S.orderEmbOfFin rfl).strictMono hij
  refine ⟨_, (T.orderIsoOfFin rfl).symm.strictMono.comp hf, fun i j => ?_⟩
  rw [(matches_pattern π T).2, (matches_pattern π S).2]
  simp only [Function.comp_apply, ← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  rfl

theorem exists_pattern_iff : (∃ S, pattern π S = β) ↔ β ≤ π := by
  constructor
  · rintro ⟨S,rfl⟩
    exact pattern_le _ _
  · rintro ⟨f,h⟩
    exact ⟨univ.image f, matched_eq h (fun i => mem_image_of_mem _ (mem_univ _))
      (by rw [card_image_of_injective _ h.1.injective]; simp)⟩

/-- Selecting twice gives the pattern on the corresponding original positions. -/
theorem restrict_matches {f : Fin β.len → Fin π.len} (h : Matches π β f)
    (U : Positions β) : pattern π (U.image f) = pattern β U := by
  have u := matches_pattern β U
  apply matched_eq (f := f ∘ (U.orderEmbOfFin rfl))
  · exact ⟨h.1.comp u.1,fun i j => (u.2 i j).trans (h.2 _ _)⟩
  · exact fun i => mem_image_of_mem _ (orderEmbOfFin_mem _ _ _)
  · exact card_image_of_injective _ h.1.injective

def interval (σ π : Pattern) : Finset Pattern :=
  (univ.image (pattern π)).filter (σ ≤ ·)

@[simp] theorem mem_interval {σ : Pattern} : β ∈ interval σ π ↔ σ ≤ β ∧ β ≤ π := by
  simp [interval,exists_pattern_iff,and_comm]

def level (A : Finset Pattern) (k : ℕ) := A.filter (·.len = k)

def Anti (A : Finset Pattern) := IsAntichain (· ≤ ·) (A : Set Pattern)

theorem level_anti (A : Finset Pattern) (k : ℕ) : Anti (level A k) := by
  intro a ha b hb hne hab
  exact hne (eq_of_length hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

def lengths (A : Finset Pattern) := A.image Pattern.len

def largest (σ π : Pattern) :=
  (range (π.len + 1)).sup fun k => (level (interval σ π) k).card

def width (σ π : Pattern) :=
  ((interval σ π).powerset.filter Anti).sup card

def widthAtMost (σ π : Pattern) (r : ℕ) :=
  ((interval σ π).powerset.filter fun A => Anti A ∧ (lengths A).card ≤ r).sup card
