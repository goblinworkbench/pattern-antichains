import PatternAntichains.Encoding

/-! All choices in §8 give the same bottom. Comparisons between bands
are automatic. The lemmas here check every comparison inside a band. -/
namespace Patterns.Encoding
open Finset AnchorData Slot
noncomputable section

variable {π : Pattern} {G : AnchorData π} {B : G.Bands}
variable {L R : Type} {E : Finset (L × R)} {D : Layout B E}
variable {f g : Pick G E}

def Layout.rowBand (D : Layout B E) : Slot G E → ℕ
  | anchor k => 2 * B.block (G.rowAt k)
  | lp i | lq i => 2 * D.ls i + 1
  | rp j | rq j => 2 * D.rs j + 1
  | site e => 2 * D.ls e.val.1 + 1

def Layout.colBand (D : Layout B E) : Slot G E → ℕ
  | anchor k => 2 * B.block (G.rowAt k)
  | lp i | lq i => 2 * D.lu i + 1
  | rp j | rq j => 2 * D.ru j + 1
  | site e => 2 * D.ru e.val.2 + 1

theorem Reading.bands (h : Reading D f) (t : Slot G E) :
    B.pos (f t) = D.rowBand t ∧ B.val (f t) = D.colBand t := by
  cases t with
  | anchor k =>
    obtain ⟨hk,r⟩ := G.anchor_rows B.rows h.chain k
    have e := B.anchor _ hk
    rw [r] at e
    exact e
  | lp i => exact (h.ltie i).1
  | lq i => exact (h.ltie i).2.1
  | rp j => exact (h.rtie j).1
  | rq j => exact (h.rtie j).2.1
  | site e => exact (h.link e).1

theorem mono_compare {α : Type} [LinearOrder α] (b : α → ℕ) (hb : Monotone b)
    {x y u v : α} (hx : b x = b u) (hy : b y = b v)
    (tie : b x = b y → (x < y ↔ u < v)) : x < y ↔ u < v := by
  rcases lt_trichotomy (b x) (b y) with h|h|h
  · exact iff_of_true (hb.reflect_lt h) (hb.reflect_lt (hx.symm.trans_lt (h.trans_eq hy)))
  · exact tie h
  · exact iff_of_false (hb.reflect_lt h).not_gt
      (hb.reflect_lt (hy.symm.trans_lt (h.trans_eq hx))).not_gt

/-- Order within a single left row. Edges occur in decreasing order of
their right column bands. -/
theorem Reading.site_pos (h : Reading D f) (H : Geometry D) (e u : E)
    (eq : e.val.1 = u.val.1) :
    f (site e) < f (site u) ↔ D.ru u.val.2 < D.ru e.val.2 := by
  have same : G.row (f (site e)) = G.row (f (site u)) := by
    rw [H.plusRow _ _ _ (h.link e).1, H.plusRow _ _ _ (h.link u).1,
      (h.labels H e).1, (h.labels H u).1, eq]
  have a := (h.link e).1.2
  have b := (h.link u).1.2
  constructor
  · intro lt
    have v := B.valMono _ _ (G.same _ _ lt same)
    rw [a,b] at v
    apply lt_of_le_of_ne (by omega)
    intro bad
    have eu : e = u := Subtype.ext (Prod.ext eq (D.ruInj bad.symm))
    exact lt.ne (congrArg (fun t => f (site t)) eu)
  · intro lt
    by_contra! bad
    have v : B.val (f (site e)) ≤ B.val (f (site u)) := by
      rcases bad.eq_or_lt with l|l
      · exact (congrArg B.val l.symm).le
      · exact B.valMono _ _ (G.same _ _ l same.symm)
    omega

/-- At a common right endpoint use the order of the left row bands.
This also covers separate gate chunks before the ordinary column. -/
theorem Reading.site_val (h : Reading D f) (H : Geometry D) (e u : E)
    (eq : e.val.2 = u.val.2) :
    π.perm (f (site e)) < π.perm (f (site u)) ↔ D.ls e.val.1 < D.ls u.val.1 := by
  have c := (h.link e).1
  have same := (h.labels H e).2
  rw [eq] at c same
  have a := (h.link u).1
  have l := same.trans (h.labels H u).2.symm
  refine ⟨fun lt => ?_, H.coreOrder _ _ _ _ _ c a l⟩
  rcases lt_trichotomy (D.ls e.val.1) (D.ls u.val.1) with x|x|x
  · exact x
  · have eu : e = u := Subtype.ext (Prod.ext (D.lsInj x) eq)
    exact False.elim (lt.ne (congrArg (fun t => π.perm (f (site t))) eu))
  · exact False.elim (lt.not_gt (H.coreOrder _ _ _ _ _ a c l.symm x))

theorem Reading.same_pos (h : Reading D f) (k : Reading D g) (H : Geometry D)
    (x y : Slot G E) (e : D.rowBand x = D.rowBand y) :
    f x < f y ↔ g x < g y := by
  have left (i j) : 2*D.ls i + 1 = 2*D.ls j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.lsInj (by omega)
    · exact fun he => by rw [he]
  have right (i j) : 2*D.rs i + 1 = 2*D.rs j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.rsInj (by omega)
    · exact fun he => by rw [he]
  have sep (i j) : 2*D.ls i + 1 ≠ 2*D.rs j + 1 := by have := D.rowSep i j; omega
  have par (a b : ℕ) : 2*a ≠ 2*b + 1 := by omega
  cases x <;> cases y <;>
    simp only [Layout.rowBand, left, right, sep, Ne.symm (sep _ _), par, Ne.symm (par _ _)] at e
  case anchor.anchor => exact h.chain.1.lt_iff_lt.trans k.chain.1.lt_iff_lt.symm
  case lp.lp | lq.lq | rp.rp | rq.rq => simp [e]
  case lp.lq i j => subst j; exact iff_of_true (h.ltie i).2.2.1 (k.ltie i).2.2.1
  case lq.lp i j => subst j; exact iff_of_false (h.ltie i).2.2.1.not_gt (k.ltie i).2.2.1.not_gt
  case rp.rq i j => subst j; exact iff_of_true (h.rtie i).2.2.1 (k.rtie i).2.2.1
  case rq.rp i j => subst j; exact iff_of_false (h.rtie i).2.2.1.not_gt (k.rtie i).2.2.1.not_gt
  case lp.site i a => subst i; exact iff_of_true (h.link a).2.1 (k.link a).2.1
  case site.lp a i => subst i; exact iff_of_false (h.link a).2.1.not_gt (k.link a).2.1.not_gt
  case lq.site i a => subst i; exact iff_of_false (h.link a).2.2.1.not_gt (k.link a).2.2.1.not_gt
  case site.lq a i => subst i; exact iff_of_true (h.link a).2.2.1 (k.link a).2.2.1
  case site.site a b => exact (h.site_pos H a b e).trans (k.site_pos H a b e).symm

theorem Reading.same_val (h : Reading D f) (k : Reading D g) (H : Geometry D)
    (x y : Slot G E) (e : D.colBand x = D.colBand y) :
    π.perm (f x) < π.perm (f y) ↔ π.perm (g x) < π.perm (g y) := by
  have left (i j) : 2*D.lu i + 1 = 2*D.lu j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.luInj (by omega)
    · exact fun he => by rw [he]
  have right (i j) : 2*D.ru i + 1 = 2*D.ru j + 1 ↔ i = j := by
    constructor
    · intro he
      exact D.ruInj (by omega)
    · exact fun he => by rw [he]
  have sep (i j) : 2*D.lu i + 1 ≠ 2*D.ru j + 1 := by have := D.colSep i j; omega
  have par (a b : ℕ) : 2*a ≠ 2*b + 1 := by omega
  cases x <;> cases y <;>
    simp only [Layout.colBand, left, right, sep, Ne.symm (sep _ _), par, Ne.symm (par _ _)] at e
  case anchor.anchor a b => exact (h.chain.2 a b).symm.trans (k.chain.2 a b)
  case lp.lp | lq.lq | rp.rp | rq.rq => simp [e]
  case lp.lq i j => subst j; exact iff_of_false (h.ltie i).2.2.2.not_gt (k.ltie i).2.2.2.not_gt
  case lq.lp i j => subst j; exact iff_of_true (h.ltie i).2.2.2 (k.ltie i).2.2.2
  case rp.rq i j => subst j; exact iff_of_true (h.rtie i).2.2.2 (k.rtie i).2.2.2
  case rq.rp i j => subst j; exact iff_of_false (h.rtie i).2.2.2.not_gt (k.rtie i).2.2.2.not_gt
  case rp.site i a => subst i; exact iff_of_true (h.link a).2.2.2.1 (k.link a).2.2.2.1
  case site.rp a i => subst i; exact iff_of_false (h.link a).2.2.2.1.not_gt (k.link a).2.2.2.1.not_gt
  case rq.site i a => subst i; exact iff_of_false (h.link a).2.2.2.2.not_gt (k.link a).2.2.2.2.not_gt
  case site.rq a i => subst i; exact iff_of_true (h.link a).2.2.2.2 (k.link a).2.2.2.2
  case site.site a b => exact (h.site_val H a b e).trans (k.site_val H a b e).symm

theorem Reading.orders (h : Reading D f) (k : Reading D g) (H : Geometry D)
    (x y : Slot G E) :
    (f x < f y ↔ g x < g y) ∧
    (π.perm (f x) < π.perm (f y) ↔ π.perm (g x) < π.perm (g y)) := by
  refine ⟨mono_compare B.pos B.posMono ((h.bands x).1.trans (k.bands x).1.symm)
    ((h.bands y).1.trans (k.bands y).1.symm) ?_, ?_⟩
  · intro e
    rw [(h.bands x).1, (h.bands y).1] at e
    exact h.same_pos k H x y e
  · let b := B.val ∘ π.perm.symm
    have hb : Monotone b := by
      intro a c l
      rcases l.eq_or_lt with rfl|l
      · exact le_rfl
      exact B.valMono _ _ (by simpa)
    have eq (p) : b (π.perm p) = B.val p := by simp [b]
    apply mono_compare b hb
    · rw [eq,eq,(h.bands x).2,(k.bands x).2]
    · rw [eq,eq,(h.bands y).2,(k.bands y).2]
    · intro e
      rw [eq,eq,(h.bands x).2,(h.bands y).2] at e
      exact h.same_val k H x y e

variable [Fintype L] [Fintype R]

def bottom (f : Pick G E) := pattern π (univ.image f)

/-- An arbitrary placement of the same roles in the target realizes the
bottom. No comparison between different vertex labels is assumed. -/
theorem Reading.contains (h : Reading D f) (k : Reading D g) (H : Geometry D)
    {S : Positions π} (into : ∀ t, g t ∈ S) : bottom f ≤ pattern π S := by
  let a := (univ.image f).orderEmbOfFin rfl
  let b := S.orderEmbOfFin rfl
  have src (i) : ∃ t, f t = a i := by
    obtain ⟨t,_,ht⟩ := mem_image.mp (show a i ∈ univ.image f from orderEmbOfFin_mem _ _ _)
    exact ⟨t,ht⟩
  have dst (t) : ∃ j, b j = g t := by
    change g t ∈ Set.range (S.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact into t
  choose u hu using src
  choose v hv using dst
  refine ⟨v ∘ u, ?_, ?_⟩
  · intro i j hij
    apply b.lt_iff_lt.mp
    rw [Function.comp_apply,Function.comp_apply,hv,hv,← (h.orders k H _ _).1,hu,hu]
    exact a.strictMono hij
  · intro i j
    have ha : Matches π (bottom f) a := matches_pattern _ _
    have hb : Matches π (pattern π S) b := matches_pattern _ _
    rw [ha.2,hb.2,Function.comp_apply,Function.comp_apply,hv,hv,
      ← (h.orders k H _ _).2,hu,hu]

theorem Reading.unique (h : Reading D f) (k : Reading D g) (H : Geometry D) :
    bottom f = bottom g :=
  le_antisymm (h.contains k H (fun _ => mem_image_of_mem _ (mem_univ _)))
    (k.contains h H (fun _ => mem_image_of_mem _ (mem_univ _)))

end
end Patterns.Encoding
