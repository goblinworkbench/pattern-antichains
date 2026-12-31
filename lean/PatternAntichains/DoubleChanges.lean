import PatternAntichains.SingleChanges
import PatternAntichains.Bridge

/-! A double move needs one bridge and two lines with the incident edge
removed. The equivalence below checks both directions on the actual table. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far Function
open scoped Classical
noncomputable section

abbrev Change (I : Type) (D : ℕ) := (I × I) × Fin D × Fin D

variable {I C V : Type} {D : ℕ}

def leftKey (c : Change I D) : Alt I D := (.inl c.1.1,c.2.1)
def rightKey (c : Change I D) : Alt I D := (.inr c.1.2,c.2.2)
def bridge (c : Change I D) : Site I I ℕ := (c.1,c.2.1.val,c.2.2.val)
def leftTip (x : Draw I D) (c : Change I D) : Site I I ℕ :=
  (c.1,c.2.1.val,(x.2 c.1.2).val)
def rightTip (x : Draw I D) (c : Change I D) : Site I I ℕ :=
  (c.1,(x.1 c.1.1).val,c.2.2.val)

theorem bridge_injective : Function.Injective (bridge (I := I) (D := D)) := by
  intro c e h
  obtain ⟨p,q⟩ := Prod.mk.inj h
  exact Prod.ext p (Prod.ext (Fin.ext (Prod.mk.inj q).1) (Fin.ext (Prod.mk.inj q).2))

variable [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)
variable (c : Change (C × V) D)

def Model.moves := (edgeSet g ×ˢ (univ : Finset (Fin D × Fin D))).filter
  fun c => c.2.1 ∈ A.left.labels c.1.1 ∧ c.2.1 < x.1 c.1.1 ∧
           c.2.2 ∈ A.right.labels c.1.2 ∧ c.2.2 ≠ x.2 c.1.2

theorem Model.mem_moves : c ∈ A.moves g x ↔
    c.1 ∈ edgeSet g ∧ c.2.1 ∈ A.left.labels c.1.1 ∧ c.2.1 < x.1 c.1.1 ∧
    c.2.2 ∈ A.right.labels c.1.2 ∧ c.2.2 ≠ x.2 c.1.2 := by
  simp only [Model.moves,mem_filter,mem_product,mem_univ,and_true]

def leftRest := (line g x (leftKey c)).erase (leftTip x c)
def rightRest := (line g x (rightKey c)).erase (rightTip x c)
def extra := insert (bridge c) (leftRest g x c ∪ rightRest g x c)

def Model.succeeds (t : Table (C × V) (C × V)) :=
  (A.openTable g t).Solves (update (assignment x).1 c.1.1 c.2.1.val)
    (update (assignment x).2 c.1.2 c.2.2.val)

theorem Model.succeeds_iff {t} (sol : (A.openTable g t).Solves (assignment x).1 (assignment x).2)
    (hc : c ∈ A.moves g x) : A.succeeds g x c t ↔ extra g x c ⊆ t := by
  rcases c with ⟨⟨i,j⟩,a,b⟩
  obtain ⟨edge,ha,_,hb,_⟩ := (A.mem_moves g x _).mp hc
  simp only [Model.succeeds,extra,insert_subset_iff,union_subset_iff]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · have e := h.2.2 i j edge
      rw [update_self,update_self] at e
      exact e
    · intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      have vj : v ≠ j := fun e => ne (by subst v; rfl)
      have e := h.2.2 i v ((right_iff _ _ _).mp hv)
      rw [update_self,update_of_ne vj] at e
      exact e
    · intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      have vi : v ≠ i := fun e => ne (by subst v; rfl)
      have e := h.2.2 v j ((left_iff _ _ _).mp hv)
      rw [update_self,update_of_ne vi] at e
      exact e
  · rintro ⟨br,l,r⟩
    refine ⟨?_,?_,?_⟩
    · intro v
      by_cases e : v = i
      · subst v; rw [update_self]; exact mem_image_of_mem _ ha
      · rw [update_of_ne e]; exact sol.1 v
    · intro v
      by_cases e : v = j
      · subst v; rw [update_self]; exact mem_image_of_mem _ hb
      · rw [update_of_ne e]; exact sol.2.1 v
    · intro v w e
      by_cases vi : v = i <;> by_cases wj : w = j
      · subst v w; rw [update_self,update_self]; exact br
      · subst v; rw [update_self,update_of_ne wj]
        exact l (mem_erase.mpr ⟨fun eq => wj (congrArg (fun z => z.1.2) eq),
          mem_image_of_mem _ ((right_iff _ _ _).mpr e)⟩)
      · subst w; rw [update_self,update_of_ne vi]
        exact r (mem_erase.mpr ⟨fun eq => vi (congrArg (fun z => z.1.1) eq),
          mem_image_of_mem _ ((left_iff _ _ _).mpr e)⟩)
      · rw [update_of_ne vi,update_of_ne wj]; exact sol.2.2 v w e

theorem Model.canon_iff (t) :
    canon A.tables (edgeSet g) t (assignment x) ↔
      A.stable g t (assignment x) ∧ ∀ c ∈ A.moves g x, ¬extra g x c ⊆ t := by
  constructor
  · intro h
    refine ⟨A.stable_of_canon g t h,?_⟩
    intro c hc he
    obtain ⟨e,_,l,_,r⟩ := (A.mem_moves _ _ _).mp hc
    exact h.double _ _ c.2.1.val c.2.2.val e l (fun eq => r (Fin.ext eq))
      ((A.succeeds_iff g x c h.valid hc).mpr he)
  · rintro ⟨h,avoid⟩
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    intro i j a b e l r success
    have ha := success.1 i
    have hb := success.2.1 j
    rw [update_self] at ha hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have hc : ((i,j),v,w) ∈ A.moves g x :=
      (A.mem_moves g x _).mpr ⟨e,hv,l,hw,fun eq => r (congrArg Fin.val eq)⟩
    exact avoid _ hc ((A.succeeds_iff g x _ h.1 hc).mp success)

theorem bridge_off (ha : c.2.1 ≠ x.1 c.1.1) (hb : c.2.2 ≠ x.2 c.1.2)
    (k) : bridge c ∉ line g x k := by
  intro h
  rcases k with ⟨i|j,a⟩
  · exact hb (Fin.ext ((left_line _ _ _ _ _).mp h).2.2.2)
  · exact ha (Fin.ext ((right_line _ _ _ _ _).mp h).2.2.1)

omit [Fintype V] in
theorem rests_sub : leftRest g x c ⊆ line g x (leftKey c) ∧
    rightRest g x c ⊆ line g x (rightKey c) := ⟨erase_subset _ _,erase_subset _ _⟩

theorem tips_mem (e : c.1 ∈ edgeSet g) :
    leftTip x c ∈ line g x (leftKey c) ∧ rightTip x c ∈ line g x (rightKey c) :=
  ⟨(left_line _ _ _ _ _).mpr ⟨e,rfl,rfl,rfl⟩,(right_line _ _ _ _ _).mpr ⟨e,rfl,rfl,rfl⟩⟩

theorem rests_disjoint (ha : c.2.1 ≠ x.1 c.1.1) :
    Disjoint (line g x (leftKey c)) (line g x (rightKey c)) := by
  apply disjoint_left.mpr
  intro z hx hu
  have h := (line_meet g x x (k := leftKey c) ha hx hu).1
  exact Sum.inl_ne_inr (congrArg Prod.fst h)

theorem extra_card (e : c.1 ∈ edgeSet g) (ha : c.2.1 ≠ x.1 c.1.1)
    (hb : c.2.2 ≠ x.2 c.1.2) :
    (extra g x c).card = 2 * (Fintype.card C - 1) + 1 := by
  have hs := rests_sub g x c
  have fresh : bridge c ∉ leftRest g x c ∪ rightRest g x c := by
    intro h
    rcases mem_union.mp h with h|h
    · exact bridge_off g x c ha hb _ (hs.1 h)
    · exact bridge_off g x c ha hb _ (hs.2 h)
  have tips := tips_mem g x c e
  rw [extra,card_insert_of_notMem fresh,card_union_of_disjoint ((rests_disjoint g x c ha).mono
    hs.1 hs.2),leftRest,rightRest,card_erase_of_mem tips.1,card_erase_of_mem tips.2,
    line_size,line_size,two_mul]

theorem extra_sub (e : c.1 ∈ edgeSet g) : extra g x c ⊆ space (edgeSet g) D := by
  have hs := rests_sub g x c
  exact insert_subset_iff.mpr ⟨mem_product.mpr ⟨e,mem_product.mpr ⟨mem_range.mpr c.2.1.isLt,
    mem_range.mpr c.2.2.isLt⟩⟩,union_subset (hs.1.trans (line_sub _ _ _))
    (hs.2.trans (line_sub _ _ _))⟩

theorem extra_free (ha : c.2.1 ≠ x.1 c.1.1) (hb : c.2.2 ≠ x.2 c.1.2) :
    Disjoint (required g x) (extra g x c) := by
  have hs := rests_sub g x c
  have l := line_off g x x (leftKey c) ha
  have r := line_off g x x (rightKey c) hb
  apply disjoint_left.mpr
  intro z hz he
  rcases mem_insert.mp he with rfl|m
  · obtain ⟨a,_,eq⟩ := mem_image.mp hz
    have key : a = c.1 := congrArg Prod.fst eq
    subst a
    exact ha (Fin.ext (congrArg (fun z => z.2.1) eq.symm))
  · exact disjoint_left.mp (disjoint_union_right.mpr ⟨l.mono_right hs.1,r.mono_right hs.2⟩) hz m

end
end Patterns.Trial
