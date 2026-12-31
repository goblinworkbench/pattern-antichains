import PatternAntichains.DoubleMean
import PatternAntichains.Sieve

/-! The support of a conditional move includes both unused tips. Conditioning
on the lower lines in this support gives the same rate even after forbidding
arbitrarily many moves on disjoint supports. -/
namespace Patterns.Trial
open Finset Matching Moment Sites Far
open scoped Classical
noncomputable section

variable {I C V : Type} {D : ℕ}

def touches (c e : Change I D) : Prop := leftKey c = leftKey e ∨ rightKey c = rightKey e

theorem same_change {c e : Change I D} (l : leftKey c = leftKey e) (r : rightKey c = rightKey e) :
    c = e :=
  Prod.ext (Prod.ext (Sum.inl.inj (Prod.mk.inj l).1) (Sum.inr.inj (Prod.mk.inj r).1))
    (Prod.ext (Prod.mk.inj l).2 (Prod.mk.inj r).2)

variable [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (A : Experiment C V D) (g : Graph C V) (x u : Draw (C × V) D)
variable (c e : Change (C × V) D)

def arms := line g x (leftKey c) ∪ line g x (rightKey c)
def footprint := insert (bridge c) (arms g x c)

omit [Fintype V] in
theorem extra_footprint : extra g x c ⊆ footprint g x c :=
  insert_subset_insert _ (union_subset_union (rests_sub g x c).1 (rests_sub g x c).2)

theorem footprint_sub (h : c.1 ∈ edgeSet g) : footprint g x c ⊆ space (edgeSet g) D :=
  insert_subset_iff.mpr ⟨extra_sub g x c h (mem_insert_self _ _),
    union_subset (line_sub _ _ _) (line_sub _ _ _)⟩

theorem footprint_free (l : c.2.1 ≠ u.1 c.1.1) (r : c.2.2 ≠ u.2 c.1.2) :
    Disjoint (required g u) (footprint g x c) := by
  apply disjoint_left.mpr
  intro z hz h
  rcases mem_insert.mp h with rfl|m
  · obtain ⟨a,_,eq⟩ := mem_image.mp hz
    have key : a = c.1 := congrArg Prod.fst eq
    subst a
    exact l (Fin.ext (congrArg (fun z => z.2.1) eq.symm))
  · exact disjoint_left.mp (disjoint_union_right.mpr
      ⟨line_off g x u (leftKey c) l,line_off g x u (rightKey c) r⟩) hz m

theorem arms_meet {z k} (h : z ∈ arms g x c) (m : z ∈ line g u k)
    (l : c.2.1 ≠ u.1 c.1.1) (r : c.2.2 ≠ u.2 c.1.2) :
    (leftKey c = k ∧ (leftKey c).1 ∈ danger g x u) ∨
    (rightKey c = k ∧ (rightKey c).1 ∈ danger g x u) := by
  rcases mem_union.mp h with a|a
  · exact Or.inl (line_meet g x u (k := leftKey c) l a m)
  · exact Or.inr (line_meet g x u (k := rightKey c) r a m)

theorem footprint_other {k} (l : c.2.1 ≠ x.1 c.1.1) (r : c.2.2 ≠ x.2 c.1.2)
    (a : leftKey c ≠ k) (b : rightKey c ≠ k) :
    Disjoint (line g x k) (footprint g x c) := by
  apply disjoint_left.mpr
  intro z hz h
  rcases mem_insert.mp h with rfl|m
  · exact bridge_off g x c l r k hz
  rcases arms_meet g x x c m hz l r with h|h
  · exact a h.1
  · exact b h.1

theorem footprint_remote (l : c.2.1 ≠ u.1 c.1.1) (r : c.2.2 ≠ u.2 c.1.2)
    (a : e.2.1 ≠ x.1 e.1.1) (b : e.2.2 ≠ x.2 e.1.2) (no : ¬ touches c e) :
    Disjoint (footprint g u e) (footprint g x c) := by
  apply disjoint_left.mpr
  intro z hz hw
  rcases mem_insert.mp hz with rfl|m
  · rcases mem_insert.mp hw with eq|k
    · exact no (Or.inl (congrArg leftKey (bridge_injective eq.symm)))
    · rcases mem_union.mp k with h|h <;> exact bridge_off g x e a b _ h
  rcases mem_insert.mp hw with rfl|k
  · rcases mem_union.mp m with h|h <;> exact bridge_off g u c l r _ h
  rcases mem_union.mp m with h|h
  · rcases arms_meet g x u c k h l r with p|p
    · exact no (Or.inl p.1)
    · exact Sum.inr_ne_inl (congrArg Prod.fst p.1)
  · rcases arms_meet g x u c k h l r with p|p
    · exact Sum.inl_ne_inr (congrArg Prod.fst p.1)
    · exact no (Or.inr p.1)

def Model.localTests := (A.affected x c).image (line g x)

theorem Model.local_sub : ∀ a ∈ A.localTests g x c, a ⊆ footprint g x c := by
  intro a ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  apply Subset.trans _ (subset_insert _ _)
  rcases mem_insert.mp (mem_inter.mp hk).2 with rfl|h
  · exact subset_union_left
  · rw [mem_singleton.mp h]
    exact subset_union_right

theorem Model.local_rate (hc : c ∈ A.moves g x) :
    sieve (space (edgeSet g) D) A.p (extra g x c) (A.localTests g x c) =
    sieve (space (edgeSet g) D) A.p ∅ (A.localTests g x c) * A.moveRate x c := by
  obtain ⟨he,_,ha,_,hb⟩ := (A.mem_moves g x c).mp hc
  have tips := rest_difference g x c he ha.ne hb
  have changed (k) (hk : k ∈ A.affected x c) :
      line g x k = line g x k ∧ (line g x k).card = Fintype.card C ∧
        (line g x k \ extra g x c).card = 1 := by
    refine ⟨rfl,line_size g x k,?_⟩
    rcases mem_insert.mp (mem_inter.mp hk).2 with rfl|r
    · rw [tips.1,card_singleton]
    · rw [mem_singleton.mp r,tips.2,card_singleton]
  have m := residual_sites A.pos A.lt A.degree (line g x) (line g x) (A.affected x c)
    (A.affected x c) (empty_subset (space (edgeSet g) D))
    (fun k _ => union_subset (line_sub _ _ _) (line_sub _ _ _)) (fun _ _ => by simp)
    (fun k hk j _ ne => by
      rw [union_idempotent,union_idempotent]
      exact disjoint_left.mpr fun _ t v =>
        ne (line_meet g x x ((A.mem_lower _ _).mp (mem_inter.mp hk).1).2.ne t v).1)
    (extra_sub g x c he) (by simp) Subset.rfl changed (fun _ h n => (n h).elim)
  have eq (R) : sieve (space (edgeSet g) D) A.p R (A.localTests g x c) =
      blocks (space (edgeSet g) D) A.p R (line g x) (line g x) (A.affected x c) := by
    simp only [sieve,Model.localTests,forall_mem_image,blocks,and_self]
  rw [empty_union,extra_card g x c he ha.ne hb,A.affected_card g x c hc] at m
  rw [eq,eq,m,Model.moveRate,Model.rMinus,Model.rPlus,Model.q,pow_succ,two_mul,pow_add]
  split <;> ring

/-- Locality of the original forbidden family relative to this move. -/
def Model.isolated (F : Table (C × V) (C × V)) (B : Finset (Table (C × V) (C × V))) :=
  Disjoint F (footprint g x c) ∧ A.localTests g x c ⊆ B ∧
    ∀ b ∈ B, b ∉ A.localTests g x c → Disjoint b (footprint g x c)

theorem Model.remote_rate (hc : c ∈ A.moves g x) {F B} (iso : A.isolated g x c F B)
    (hf : F ⊆ space (edgeSet g) D) (sub : ∀ b ∈ B, b ⊆ space (edgeSet g) D)
    (W : Finset (Table (C × V) (C × V))) (small : ∀ b ∈ W, b ⊆ space (edgeSet g) D)
    (away : ∀ b ∈ W, Disjoint b (footprint g x c)) :
    sieve (space (edgeSet g) D) A.p (F ∪ extra g x c) (B ∪ W) =
      sieve (space (edgeSet g) D) A.p F (B ∪ W) * A.moveRate x c := by
  exact sieve_isolate hf (extra_footprint g x c)
    (footprint_sub g x c ((A.mem_moves g x c).mp hc).1) iso.1
    (fun b hb => (mem_union.mp hb).elim (sub b) (small b))
    (iso.2.1.trans subset_union_left) (A.local_sub g x c)
    (fun b hb h => (mem_union.mp hb).elim (fun z => iso.2.2 b z h) (away b))
    (A.local_rate g x c hc)

/-- Three distinct residual lines suffice for the joint bound. For a
cross-draw pair the two arms of the first move are isolated from all
lines of the second draw. The bridges need not be different. -/
theorem extra_union_lower (hc : c.1 ∈ edgeSet g) (he : e.1 ∈ edgeSet g)
    (a : c.2.1 ≠ x.1 c.1.1) (b : c.2.2 ≠ x.2 c.1.2)
    (l : c.2.1 ≠ u.1 c.1.1) (r : c.2.2 ≠ u.2 c.1.2)
    (distinct : c ≠ e ∨ (leftKey c).1 ∉ danger g x u ∧ (rightKey c).1 ∉ danger g x u) :
    3 * (Fintype.card C - 1) + 1 ≤ (extra g x c ∪ extra g u e).card := by
  have dis : Disjoint (line g u (leftKey e)) (footprint g x c) ∨
      Disjoint (line g u (rightKey e)) (footprint g x c) := by
    by_cases h : Disjoint (line g u (leftKey e)) (footprint g x c)
    · exact Or.inl h
    right
    obtain ⟨z,hz,m⟩ := not_disjoint_iff.mp h
    rcases mem_insert.mp m with rfl|m
    · exact (bridge_off g u c l r _ hz).elim
    rcases arms_meet g x u c m hz l r with p|p
    · apply disjoint_left.mpr
      intro w hw v
      rcases mem_insert.mp v with rfl|v
      · exact bridge_off g u c l r _ hw
      rcases arms_meet g x u c v hw l r with q|q
      · exact Sum.inl_ne_inr (congrArg Prod.fst q.1)
      · exact distinct.elim (fun ne => ne (same_change p.1 q.1)) (fun free => free.1 p.2)
    · exact (Sum.inr_ne_inl (congrArg Prod.fst p.1)).elim
  have grow (R) (hr : R ⊆ extra g u e) (hd : Disjoint R (footprint g x c))
      (size : R.card = Fintype.card C - 1) :
      3 * (Fintype.card C - 1) + 1 ≤ (extra g x c ∪ extra g u e).card := by
    apply le_trans _ (card_le_card (union_subset_union (Subset.refl (extra g x c)) hr))
    rw [card_union_of_disjoint (hd.symm.mono_left (extra_footprint g x c)),
      extra_card g x c hc a b,size]
    omega
  have tips := tips_mem g u e he
  rcases dis with d|d
  · exact grow (leftRest g u e) (fun _ h => mem_insert_of_mem (mem_union_left _ h))
      (d.mono_left (rests_sub g u e).1) (by rw [leftRest,card_erase_of_mem tips.1,line_size])
  · exact grow (rightRest g u e) (fun _ h => mem_insert_of_mem (mem_union_right _ h))
      (d.mono_left (rests_sub g u e).2) (by rw [rightRest,card_erase_of_mem tips.2,line_size])

omit [DecidableEq C] [DecidableEq V] [Fintype V] in
theorem Model.rate_bounds : 0 ≤ A.moveRate x c ∧
    A.moveRate x c ≤ A.p^(2 * (Fintype.card C - 1) + 1) := by
  have hq : A.q ≤ A.p := by
    simpa only [pow_one] using pow_le_pow_of_le_one A.pos.le A.lt.le A.degree
  have h : 0 ≤ A.rMinus := div_nonneg
    (mul_nonneg (pow_nonneg A.pos.le _) (sub_nonneg.mpr A.lt.le)) (sub_nonneg.mpr A.q_lt.le)
  have hp : 0 ≤ A.rPlus := pow_nonneg A.pos.le _
  have u : A.rMinus ≤ A.rPlus := (div_le_iff₀ (sub_pos.mpr A.q_lt)).mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hq 1) hp)
  have e : A.p^(2 * (Fintype.card C - 1) + 1) = A.p * A.rPlus * A.rPlus := by
    rw [pow_succ,two_mul,pow_add,Model.rPlus]
    ring
  rw [Model.moveRate,e]
  have t := mul_le_mul_of_nonneg_left u A.pos.le
  split
  · exact ⟨mul_nonneg (mul_nonneg A.pos.le h) h,mul_le_mul t u h (mul_nonneg A.pos.le hp)⟩
  · exact ⟨mul_nonneg (mul_nonneg A.pos.le h) hp,mul_le_mul_of_nonneg_right t hp⟩

theorem Model.mu_nonneg : 0 ≤ A.mu g x := by
  rw [← A.sum_rates]
  exact sum_nonneg fun c _ => (A.rate_bounds x c).1

end
end Patterns.Trial
