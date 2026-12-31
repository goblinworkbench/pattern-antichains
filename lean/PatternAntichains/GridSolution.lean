import PatternAntichains.PhysicalSites
import PatternAntichains.SelectedTrack

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

/-- Ordinary assignment with the hub restricted by the observed bits.
The auxiliary values of x at gate indices play no role. -/
def Blueprint.Solvable (A : Word l) (O : B.Input → Prop) :=
  ∃ (x : Fin m → Fin B.D) (y : Fin n → Fin B.D),
    (∀ i, l ≤ i.val → (x i).val ∈ B.left i) ∧
    (∀ j, (y j).val ∈ B.right j) ∧ B.need (y B.hub).val ⊆ A ∧
    ∀ e : B.G, O (e,x e.val.1,y e.val.2)

def Blueprint.success (S : Positions (top B.M)) :=
  B.Solvable (B.word S) (fun w => B.dot w ∈ S)

theorem Blueprint.read_solution {S : Positions (top B.M)} {x y}
    (h : (B.plan.table S).Solves x y) : B.success S := by
  have a (i) : B.allowed i (x i) := by
    obtain ⟨p,_,q,t⟩ := (h.1 i).1
    have e := B.named_left q
    rwa [Plan.left_name (.inl t)] at e
  have b (j) : y j < B.D ∧ y j ∈ B.right j := by
    obtain ⟨p,_,q,t⟩ := (h.2.1 j).1
    have e := B.named_right q
    rwa [Plan.right_label (.inl t)] at e
  let u : Fin m → Fin B.D := fun i => ⟨x i,(a i).1⟩
  let v : Fin n → Fin B.D := fun j => ⟨y j,(b j).1⟩
  refine ⟨u,v,?_,fun j => (b j).2,?_,fun e =>
    (B.dot_iff S (e,u e.val.1,v e.val.2)).mp
    (h.2.2 _ _ (mem_union_left _ e.property))⟩
  · intro i g
    have e := (a i).2
    rwa [if_neg g.not_gt] at e
  intro k hk
  obtain ⟨p,_,q,t⟩ := h.2.2 _ _ (B.gate_edge k)
  have eq := (B.named_core q t).2.2.resolve_right (not_not.mpr hk)
  obtain ⟨s,hs,g,w⟩ := (h.1 (B.gate k)).1
  rw [eq] at w
  exact (B.bit_mem k S).mpr (B.only_key g w ▸ hs)

def Blueprint.extend (A : Word l) (x : Fin m → Fin B.D) (i : Fin m) :=
  if h : i.val < l then (if (⟨i.val,h⟩ : Fin l) ∈ A then 1 else 0) else (x i).val

theorem Blueprint.extend_gate (A x k) :
    B.extend A x (B.gate k) = if k ∈ A then 1 else 0 := by
  rw [extend,dif_pos (show (B.gate k).val < l from k.isLt)]
  rfl

theorem Blueprint.write_solution {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S)
    (h : B.success S) : ∃ x y, (B.plan.table S).Solves x y := by
  obtain ⟨x,y,u,v,g,w⟩ := h
  let A := B.word S
  refine ⟨B.extend A x,fun j => (y j).val,?_,fun j => (right_iff H _ _).mpr
    ⟨(y j).isLt,v j⟩,?_⟩
  · intro i
    apply (left_iff H _ _).mpr
    by_cases f : i.val < l
    · let k : Fin l := ⟨i.val,f⟩
      change B.allowed (B.gate k) (B.extend A x (B.gate k)) ∧ _
      have e : i = B.gate k := rfl
      rw [e,B.extend_gate]
      refine ⟨(B.gate_label k).mpr (by split <;> decide),fun hh => ⟨k,?_,rfl⟩⟩
      by_contra bad
      have z := hh.2
      rw [if_neg (show k ∉ A from bad)] at z
      contradiction
    rw [extend,dif_neg f]
    exact ⟨⟨(x i).isLt,by rw [if_neg f]; exact u i (le_of_not_gt f)⟩,fun z => (f z.1).elim⟩
  intro i j e
  rcases mem_union.mp e with o|k
  · rw [extend,dif_neg (B.ord _ o).not_gt]
    exact (B.dot_iff S (⟨(i,j),o⟩,x i,y j)).mpr (w ⟨(i,j),o⟩)
  obtain ⟨k,_,e⟩ := mem_image.mp k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [B.extend_gate]
  refine B.chunk_hit H ?_ (y B.hub).isLt
  split
  · exact ⟨by decide,.inl rfl⟩
  rename_i bad
  exact ⟨by decide,.inr fun hk => bad (g hk)⟩

theorem Blueprint.success_full : B.success univ := by
  have lx (i : Fin m) : ∃ a : Fin B.D, l ≤ i.val → a.val ∈ B.left i := by
    by_cases h : l ≤ i.val
    · obtain ⟨a,ha,t⟩ := B.leftSome i h
      exact ⟨⟨a,ha⟩,fun _ => t⟩
    exact ⟨⟨0,by have := B.big; omega⟩,fun e => (h e).elim⟩
  choose x hx using lx
  choose y hy v using B.rightSome
  exact ⟨x,fun j => ⟨y j,hy j⟩,hx,v,fun k _ => (B.bit_mem _ _).mpr (mem_univ _),
    fun _ => mem_univ _⟩

theorem Blueprint.source : ∃ f, Reading B.plan.layout f := by
  obtain ⟨x,y,h⟩ := B.write_solution (strips_full (by have := B.wide; omega)) B.success_full
  exact B.cells.source h

def Blueprint.pick := B.source.choose
def Blueprint.bottom := Encoding.bottom B.pick

theorem Blueprint.qualified {π : Pattern} (p : Reserve.Padding B.D (top B.M) π)
    {S : Positions (top B.M)} {U : Positions π} (h : p.Picks S U)
    (H : Strips (B.L/2) B.M S) (v : B.success S) :
    Qualified B.plan B.tiles B.gates p U :=
  ⟨S,h,hits H,B.covered H,B.chain H,B.write_solution H v⟩

theorem Blueprint.encoding {π : Pattern} (p : Reserve.Padding B.D (top B.M) π)
    {S : Positions (top B.M)} {U : Positions π} (h : p.Picks S U)
    (H : Strips (B.L/2) B.M S) :
    B.bottom ≤ pattern π U ↔ B.success S := by
  have f : Reading B.plan.layout B.pick := B.source.choose_spec
  rw [bottom,padded_encoding f B.cells p h]
  exact ⟨fun ⟨_,_,_,v⟩ => B.read_solution v,fun v => ⟨B.chain H,B.write_solution H v⟩⟩

/-- Specialization with no geometric or chain hypotheses. -/
theorem Blueprint.menu {π : Pattern} (p : Reserve.Padding B.D (top B.M) π)
    (A : Finset (Positions π)) (t : Word l → ℝ) (ht : Antitone t) {r : ℕ}
    (good : ∀ U ∈ A, ∃ S, p.Picks S U ∧ Strips (B.L/2) B.M S ∧ B.success S)
    (groups : ∀ U ∈ A, ∀ V ∈ A, U.card < V.card →
      t (paddedBits B.gates p U) < t (paddedBits B.gates p V))
    (few : (A.image card).card ≤ r) :
    Anti (A.image (pattern π)) ∧ A.card ≤ widthAtMost B.bottom π r := by
  refine padded_menu B.gates p B.source.choose_spec B.cells B.tiles A t ht ?_ groups few
  intro U h
  obtain ⟨S,u,v,w⟩ := good _ h
  exact B.qualified p u v w

end
end Patterns.Array
