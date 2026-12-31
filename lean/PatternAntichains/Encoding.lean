import PatternAntichains.Localization
import PatternAntichains.Pairs
import Mathlib.Tactic.DeriveFintype

/-! The encoding lemma (§8), with the local geometry separated from the
choice of witnesses. A table is read directly from a subset of the top.
The same label must work for every edge at a given vertex. -/
namespace Patterns.Encoding
open Finset AnchorData
open scoped Classical
noncomputable section

variable {π : Pattern} {G : AnchorData π} {B : G.Bands}
variable {L R : Type} {E : Finset (L × R)}

/-- Row and column gaps, and the local column-to-label map at right vertices.
The left labels are read directly from pairs of consecutive rows. -/
structure Layout (B : G.Bands) (E : Finset (L × R)) where
  ls : L → ℕ
  lu : L → ℕ
  rs : R → ℕ
  ru : R → ℕ
  base : L → ℕ
  label : R → Fin π.len → ℕ
  leftGap : ∀ i, 2 ≤ ls i ∧ ls i + 2 ≤ lu i ∧ lu i + 2 ≤ B.last
  rightGap : ∀ j, 2 ≤ rs j ∧ rs j + 2 ≤ ru j ∧ ru j + 2 ≤ B.last
  rowSep : ∀ i j, ls i < rs j
  colSep : ∀ i j, lu i < ru j
  lsInj : Function.Injective ls
  luInj : Function.Injective lu
  rsInj : Function.Injective rs
  ruInj : Function.Injective ru
  neighbor : ∀ i, ∃ j, (i,j) ∈ E

variable (D : Layout B E)

def At (B : G.Bands) (s u : ℕ) (p : Fin π.len) :=
  B.pos p = 2*s + 1 ∧ B.val p = 2*u + 1

def Layout.left (i : L) (p : Fin π.len) := At B (D.ls i) (D.lu i) p
def Layout.right (j : R) (p : Fin π.len) := At B (D.rs j) (D.ru j) p
def Layout.core (i : L) (j : R) (p : Fin π.len) := At B (D.ls i) (D.ru j) p
def Layout.name (i : L) (p : Fin π.len) := (G.row p - D.base i) / 2

def Layout.LeftPair (i : L) (a : ℕ) (p q : Fin π.len) :=
  D.left i p ∧ D.left i q ∧ D.name i p = a ∧ D.name i q = a ∧
    G.row p < G.row q ∧ π.perm q < π.perm p

def Layout.RightPair (j : R) (b : ℕ) (p q : Fin π.len) :=
  D.right j p ∧ D.right j q ∧ D.label j p = b ∧ D.label j q = b ∧
    p < q ∧ π.perm p < π.perm q

/-- Ties and sites are tested separately. In particular the site predicate
does not impose either availability test. -/
def Layout.table (S : Positions π) : TableSystem L R where
  edge i j := (i,j) ∈ E
  left i a := ∃ p ∈ S, ∃ q ∈ S, D.LeftPair i a p q
  right j b := ∃ p ∈ S, ∃ q ∈ S, D.RightPair j b p q
  site i j a b := ∃ z ∈ S, D.core i j z ∧ D.name i z = a ∧ D.label j z = b

/-- The physical obligations inside the bands, independent of the selected set. -/
structure Geometry : Prop where
  start : ∀ i p, D.left i p → D.base i ≤ G.row p
  leftOrder : ∀ i p q, D.left i p → D.left i q → D.name i p < D.name i q →
    π.perm p < π.perm q
  rightOrder : ∀ j p q, D.right j p → D.right j q → p < q → D.label j q ≤ D.label j p
  columns : ∀ j p q, B.val p = 2*D.ru j+1 → B.val q = 2*D.ru j+1 →
    π.perm p < π.perm q → D.label j p ≤ D.label j q
  plusRow : ∀ i j z, D.core i j z → G.row z = D.base i + 2*D.name i z + 1
  middle : ∀ j b p q, D.RightPair j b p q → ∀ i z, D.core i j z → D.label j z = b →
    π.perm p < π.perm z ∧ π.perm z < π.perm q
  coreOrder : ∀ i k j z w, D.core i j z → D.core k j w → D.label j z = D.label j w →
    D.ls i < D.ls k → π.perm z < π.perm w

/-- A bottom has one slot per anchor row, two per vertex, and one per edge. -/
inductive Slot (G : AnchorData π) (E : Finset (L × R)) where
  | anchor (k : Fin (height G))
  | lp (i : L)
  | lq (i : L)
  | rp (j : R)
  | rq (j : R)
  | site (e : E)
  deriving Fintype

open Slot
variable {D}
abbrev Pick (G : AnchorData π) (E : Finset (L × R)) := Slot G E → Fin π.len

/-- Only comparisons involving a single tie pair or an incident edge. -/
structure Reading (D : Layout B E) (f : Pick G E) : Prop where
  chain : Matches π (increasing (height G)) (fun k => f (anchor k))
  ltie : ∀ i, D.left i (f (lp i)) ∧ D.left i (f (lq i)) ∧
    f (lp i) < f (lq i) ∧ π.perm (f (lq i)) < π.perm (f (lp i))
  rtie : ∀ j, D.right j (f (rp j)) ∧ D.right j (f (rq j)) ∧
    f (rp j) < f (rq j) ∧ π.perm (f (rp j)) < π.perm (f (rq j))
  link : ∀ e : E, D.core e.val.1 e.val.2 (f (site e)) ∧
    f (lp e.val.1) < f (site e) ∧ f (site e) < f (lq e.val.1) ∧
    π.perm (f (rp e.val.2)) < π.perm (f (site e)) ∧
    π.perm (f (site e)) < π.perm (f (rq e.val.2))

variable {f g : Pick G E} {S : Positions π}

theorem name_mono (D : Layout B E) (i : L) : Monotone (D.name i) :=
  fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right (B.rows h) _)

/-- The two left ties cannot be on one row. A core intervenes in position
and is in a later column band. -/
theorem Reading.left_pair (h : Reading D f) (H : Geometry D) (i : L) :
    D.LeftPair i (D.name i (f (lp i))) (f (lp i)) (f (lq i)) := by
  obtain ⟨a,b,p,v⟩ := h.ltie i
  obtain ⟨j,hj⟩ := D.neighbor i
  obtain ⟨c,x,y,_⟩ := h.link ⟨(i,j),hj⟩
  have before : B.val (f (lp i)) < B.val (f (site ⟨(i,j),hj⟩)) := by
    rw [a.2,c.2]
    change 2*D.lu i + 1 < 2*D.ru j + 1
    have := D.colSep i j
    omega
  refine ⟨a,b,rfl,le_antisymm ?_ (name_mono D i p.le), ?_,v⟩
  · exact le_of_not_gt fun l => v.not_gt (H.leftOrder i _ _ a b l)
  · apply lt_of_lt_of_le _ (B.rows y.le)
    exact (B.rows x.le).lt_of_ne fun e => before.not_ge (B.valMono _ _ (G.same _ _ x e))

theorem Reading.right_pair (h : Reading D f) (H : Geometry D) (j : R) :
    D.RightPair j (D.label j (f (rp j))) (f (rp j)) (f (rq j)) := by
  obtain ⟨a,b,p,v⟩ := h.rtie j
  exact ⟨a,b,rfl,le_antisymm (H.rightOrder j _ _ a b p) (H.columns j _ _ a.2 b.2 v),p,v⟩

theorem Reading.labels (h : Reading D f) (H : Geometry D) (e : E) :
    D.name e.val.1 (f (site e)) = D.name e.val.1 (f (lp e.val.1)) ∧
    D.label e.val.2 (f (site e)) = D.label e.val.2 (f (rp e.val.2)) := by
  obtain ⟨c,x,y,u,v⟩ := h.link e
  have l := h.left_pair H e.val.1
  have r := h.right_pair H e.val.2
  exact ⟨le_antisymm ((name_mono D _ y.le).trans_eq l.2.2.2.1) (name_mono D _ x.le),
    le_antisymm ((H.columns _ _ _ c.2 r.2.1.2 v).trans_eq r.2.2.2.1)
      (H.columns _ _ _ r.1.2 c.2 u)⟩

theorem Reading.solves (h : Reading D f) (H : Geometry D) (into : ∀ t, f t ∈ S) :
    (D.table S).Solves (fun i => D.name i (f (lp i))) (fun j => D.label j (f (rp j))) :=
  ⟨fun i => ⟨_,into _,_,into _,h.left_pair H i⟩,
   fun j => ⟨_,into _,_,into _,h.right_pair H j⟩,
   fun i j e => ⟨_,into _,(h.link ⟨(i,j),e⟩).1,h.labels H ⟨(i,j),e⟩⟩⟩

/-- Conversely choose one mark per open site. Every such choice fits
between the two selected ties at each endpoint. -/
theorem Geometry.read (H : Geometry D) (chain : increasing (height G) ≤ pattern π S)
    {x : L → ℕ} {y : R → ℕ} (sol : (D.table S).Solves x y) :
    ∃ f : Pick G E, Reading D f ∧ ∀ t, f t ∈ S := by
  obtain ⟨a,ha⟩ := chain
  let u := S.orderEmbOfFin rfl
  have lhs (i) : ∃ p q, p ∈ S ∧ q ∈ S ∧ D.LeftPair i (x i) p q := by
    obtain ⟨p,hp,q,hq,t⟩ := sol.1 i
    exact ⟨p,q,hp,hq,t⟩
  have rhs (j) : ∃ p q, p ∈ S ∧ q ∈ S ∧ D.RightPair j (y j) p q := by
    obtain ⟨p,hp,q,hq,t⟩ := sol.2.1 j
    exact ⟨p,q,hp,hq,t⟩
  have sites (e : E) : ∃ z ∈ S, D.core e.val.1 e.val.2 z ∧ D.name e.val.1 z = x e.val.1 ∧
      D.label e.val.2 z = y e.val.2 := sol.2.2 _ _ e.property
  choose p q hl using lhs
  choose r s hr using rhs
  choose z hz using sites
  let f : Pick G E
    | anchor k => u (a k)
    | lp i => p i
    | lq i => q i
    | rp j => r j
    | rq j => s j
    | site e => z e
  refine ⟨f, ⟨(matches_pattern _ _).comp ha, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨_,_,h,k,_,_,l,v⟩ := hl i
    exact ⟨h,k,B.rows.reflect_lt l,v⟩
  · intro j
    obtain ⟨_,_,h,k,_,_,l,v⟩ := hr j
    exact ⟨h,k,l,v⟩
  · intro e
    obtain ⟨_,c,cx,cy⟩ := hz e
    obtain ⟨_,_,h,k,hp,hq,l,_⟩ := hl e.val.1
    have low := H.start _ _ h
    have high := H.start _ _ k
    have t := H.plusRow _ _ _ c
    rw [cx] at t
    unfold Layout.name at hp hq
    have eq : G.row (z e) = G.row (q e.val.1) := by omega
    refine ⟨c,B.rows.reflect_lt (l.trans_eq eq.symm),?_,
      H.middle _ _ _ _ (hr e.val.2).2.2 _ _ c cy⟩
    have before : B.val (q e.val.1) < B.val (z e) := by
      rw [k.2,c.2]
      have := D.colSep e.val.1 e.val.2
      omega
    change z e < q e.val.1
    by_contra! bad
    rcases bad.eq_or_lt with hbad|bad
    · exact before.ne (congrArg B.val hbad)
    · exact before.not_ge (B.valMono _ _ (G.same _ _ bad eq.symm))
  · intro t
    cases t with
    | anchor k => exact orderEmbOfFin_mem _ _ _
    | lp i => exact (hl i).1
    | lq i => exact (hl i).2.1
    | rp j => exact (hr j).1
    | rq j => exact (hr j).2.1
    | site e => exact (hz e).1

end
end Patterns.Encoding
