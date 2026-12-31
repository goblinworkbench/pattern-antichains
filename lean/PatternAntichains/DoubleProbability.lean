import PatternAntichains.DoubleChanges

/-! Probability of an actual double move conditional on the assignment
being a solution with no improving single change (§6.3). -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] {D : ℕ}
variable (A : Experiment C V D) (g : Graph C V) (x : Draw (C × V) D)
variable (c : Change (C × V) D)

theorem rest_difference (e : c.1 ∈ edgeSet g) (ha : c.2.1 ≠ x.1 c.1.1)
    (hb : c.2.2 ≠ x.2 c.1.2) :
    line g x (leftKey c) \ extra g x c = {leftTip x c} ∧
    line g x (rightKey c) \ extra g x c = {rightTip x c} := by
  have dis := rests_disjoint g x c ha
  have hs := rests_sub g x c
  have tips := tips_mem g x c e
  constructor
  · ext z
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨m,n⟩
      by_contra ne
      exact n (mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨ne,m⟩)))
    · rintro rfl
      refine ⟨tips.1,?_⟩
      intro h
      rcases mem_insert.mp h with eq|h
      · exact bridge_off g x c ha hb (leftKey c) (eq ▸ tips.1)
      rcases mem_union.mp h with l|r
      · exact (mem_erase.mp l).1 rfl
      · exact disjoint_left.mp dis tips.1 (hs.2 r)
  · ext z
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨m,n⟩
      by_contra ne
      exact n (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨ne,m⟩)))
    · rintro rfl
      refine ⟨tips.2,?_⟩
      intro h
      rcases mem_insert.mp h with eq|h
      · exact bridge_off g x c ha hb (rightKey c) (eq ▸ tips.2)
      rcases mem_union.mp h with l|r
      · exact disjoint_left.mp dis (hs.1 l) tips.2
      · exact (mem_erase.mp r).1 rfl

theorem extra_other (ha : c.2.1 ≠ x.1 c.1.1) (hb : c.2.2 ≠ x.2 c.1.2)
    {k : Alt (C × V) D} (ne : k.2 ≠ current x k.1)
    (l : k ≠ leftKey c) (r : k ≠ rightKey c) :
    Disjoint (line g x k) (extra g x c) := by
  apply disjoint_left.mpr
  intro z hz he
  have hs := rests_sub g x c
  rcases mem_insert.mp he with rfl|m
  · exact bridge_off g x c ha hb _ hz
  rcases mem_union.mp m with u|v
  · exact l (line_meet g x x ne hz (hs.1 u)).1
  · exact r (line_meet g x x ne hz (hs.2 v)).1

def Model.affected := A.lower x ∩ {leftKey c,rightKey c}

theorem Model.affected_card (hc : c ∈ A.moves g x) :
    (A.affected x c).card = if c.2.2 < x.2 c.1.2 then 2 else 1 := by
  obtain ⟨_,a,l,b,_⟩ := (A.mem_moves g x c).mp hc
  have hl : leftKey c ∈ A.lower x := (A.mem_lower _ _).mpr ⟨a,l⟩
  have hr : rightKey c ∈ A.lower x ↔ c.2.2 < x.2 c.1.2 :=
    (A.mem_lower _ _).trans (and_iff_right b)
  have ne : leftKey c ≠ rightKey c := fun h => Sum.inl_ne_inr (congrArg Prod.fst h)
  by_cases h : c.2.2 < x.2 c.1.2
  · have sub : {leftKey c,rightKey c} ⊆ A.lower x :=
      insert_subset_iff.mpr ⟨hl,singleton_subset_iff.mpr (hr.mpr h)⟩
    rw [Model.affected,inter_eq_right.mpr sub,if_pos h,card_pair ne]
  · have eq : A.affected x c = {leftKey c} := by
      ext k
      simp only [Model.affected,mem_inter,mem_insert,mem_singleton]
      exact ⟨fun k' => k'.2.resolve_right fun e => h (hr.mp (e ▸ k'.1)),
        fun e => ⟨e.symm ▸ hl,Or.inl e⟩⟩
    rw [eq,if_neg h,card_singleton]

def Model.singleBlock (r : Table (C × V) (C × V)) :=
  blocks (space (edgeSet g) D) A.p r (line g x) (line g x) (A.lower x)

theorem Model.condition_extra (hc : c ∈ A.moves g x) :
    A.singleBlock g x (required g x ∪ extra g x c) = A.singleBlock g x (required g x) *
      A.p^(2 * (Fintype.card C - 1) + 1) *
      ((1-A.p)/(1-A.q))^(if c.2.2 < x.2 c.1.2 then 2 else 1 : ℕ) := by
  obtain ⟨e,_,a,_,b⟩ := (A.mem_moves g x c).mp hc
  have tips := rest_difference g x c e a.ne b
  have changed (k) (hk : k ∈ A.affected x c) :
      line g x k = line g x k ∧ (line g x k).card = Fintype.card C ∧
        (line g x k \ extra g x c).card = 1 := by
    refine ⟨rfl,line_size g x k,?_⟩
    rcases mem_insert.mp (mem_inter.mp hk).2 with rfl|r
    · rw [tips.1,card_singleton]
    · rw [mem_singleton.mp r,tips.2,card_singleton]
  have other (k) (hk : k ∈ A.lower x) (out : k ∉ A.affected x c) :
      Disjoint (line g x k ∪ line g x k) (extra g x c) := by
    rw [union_idempotent]
    apply extra_other g x c a.ne b ((A.mem_lower x k).mp hk).2.ne
    · exact fun eq => out (mem_inter.mpr ⟨hk,mem_insert.mpr (Or.inl eq)⟩)
    · exact fun eq => out (mem_inter.mpr ⟨hk,mem_insert.mpr (Or.inr (mem_singleton.mpr eq))⟩)
  have m := residual_sites A.pos A.lt A.degree (line g x) (line g x) (A.lower x) (A.affected x c)
    (used_sub (edgeSet g) x) (fun k _ => union_subset (line_sub _ _ _) (line_sub _ _ _))
    (fun k hk => by
      rw [union_idempotent]
      exact line_off g x x k ((A.mem_lower _ _).mp hk).2.ne)
    (fun k hk l _ ne => by
      rw [union_idempotent,union_idempotent]
      exact disjoint_left.mpr fun _ u v =>
        ne (line_meet g x x ((A.mem_lower _ _).mp hk).2.ne u v).1)
    (extra_sub g x c e) (extra_free g x c a.ne b) inter_subset_left changed other
  rw [extra_card g x c e a.ne b,A.affected_card g x c hc] at m
  exact m

def Model.rMinus := A.p^(Fintype.card C - 1) * (1-A.p) / (1-A.q)
def Model.rPlus := A.p^(Fintype.card C - 1)
def Model.moveRate := A.p * A.rMinus *
    (if c.2.2 < x.2 c.1.2 then A.rMinus else A.rPlus)

/-- The common factor is the mass of solutions with no improving single
move, including the sites of the original assignment. -/
theorem Model.double_mass (hx : A.valid x) (hc : c ∈ A.moves g x) :
    (∑ t ∈ (space (edgeSet g) D).powerset with
      A.stable g t (assignment x) ∧ A.succeeds g x c t,
      siteWeight (space (edgeSet g) D) A.p t) =
    (∑ t ∈ (space (edgeSet g) D).powerset with A.stable g t (assignment x),
      siteWeight (space (edgeSet g) D) A.p t) * A.moveRate x c := by
  have stable : (∑ t ∈ (space (edgeSet g) D).powerset with A.stable g t (assignment x),
      siteWeight (space (edgeSet g) D) A.p t) = A.singleBlock g x (required g x) := by
    unfold Model.singleBlock blocks
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter, A.stable_iff g x, hx, true_and, and_self]
  have hit : (∑ t ∈ (space (edgeSet g) D).powerset with
      A.stable g t (assignment x) ∧ A.succeeds g x c t,
      siteWeight (space (edgeSet g) D) A.p t) =
      A.singleBlock g x (required g x ∪ extra g x c) := by
    unfold Model.singleBlock blocks
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_filter, union_subset_iff, and_self]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨h,v⟩
      have l := (A.stable_iff g x t).mp h
      exact ⟨⟨l.2.1,(A.succeeds_iff g x c h.1 hc).mp v⟩,l.2.2⟩
    · rintro ⟨⟨m,n⟩,v⟩
      have h := (A.stable_iff g x t).mpr ⟨hx,m,v⟩
      exact ⟨h,(A.succeeds_iff g x c h.1 hc).mpr n⟩
  rw [hit,stable,A.condition_extra g x c hc,Model.moveRate,Model.rMinus,Model.rPlus,
    pow_succ,two_mul,pow_add]
  split <;> ring

end
end Patterns.Trial
