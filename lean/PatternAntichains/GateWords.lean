import PatternAntichains.Localization
import PatternAntichains.Selector

/-! Word monotonicity for actual subsets of a common top permutation. -/
namespace Patterns
open Finset
open scoped Classical
noncomputable section

namespace AnchorData
variable {π : Pattern} {G : AnchorData π} {B : G.Bands}

/-- Local layout of a gate. The even local rows are the high ties.
The odd rows have low ties and may also carry later-column core marks. -/
structure Gate (B : G.Bands) where
  s : ℕ
  u : ℕ
  first : 2 ≤ s
  sep : s + 2 ≤ u
  last : u + 2 ≤ B.last
  base : ℕ
  bit : Fin π.len
  bitPos : B.pos bit = 2*s+1
  bitVal : B.val bit = 2*u+1
  bitRow : G.row bit = base+2
  unique : ∀ i, B.pos i = 2*s+1 → B.val i = 2*u+1 → G.row i = base+2 → i = bit
  bounds : ∀ i, B.pos i = 2*s+1 → B.val i = 2*u+1 → base ≤ G.row i ∧ G.row i < base+4
  labels : ∀ i j, B.pos i = 2*s+1 → B.val i = 2*u+1 →
    B.pos j = 2*s+1 → B.val j = 2*u+1 →
    (G.row i - base) / 2 < (G.row j - base) / 2 → π.perm i < π.perm j
  fall : ∀ i j a, B.pos i = 2*s+1 → B.val i = 2*u+1 →
    B.pos j = 2*s+1 → B.val j = 2*u+1 →
    G.row i = base + 2*a → G.row j = base + 2*a + 1 → π.perm j < π.perm i

namespace Gate
variable (K : Gate B) {S T : Positions π}

def Tie (i : Fin π.len) := B.pos i = 2*K.s+1 ∧ B.val i = 2*K.u+1

/-- Only the three long ties and the two relevant gate chunks need witnesses.
The singleton high tie for label one is the bit being tested. -/
structure Covered (S : Positions π) : Prop where
  high : ∃ i ∈ S, K.Tie i ∧ G.row i = K.base
  low : ∀ a : ℕ, a < 2 → ∃ i ∈ S, K.Tie i ∧ G.row i = K.base + 2*a + 1
  chunk : ∀ a : ℕ, a < 2 → ∃ i ∈ S, 2*K.u+1 < B.val i ∧ G.row i = K.base + 2*a + 1

/-- Use all ties in the target subset. -/
def band (T : Positions π) : GateBand π (K.bit ∈ T) where
  row i := G.row i - K.base
  tie := T.filter K.Tie
  bounded := by
    intro i hi
    have h := (mem_filter.mp hi).2
    have := K.bounds i h.1 h.2
    omega
  ordered := by
    intro i _ j _ hij
    exact Nat.sub_le_sub_right (B.rows hij.le) _
  labels := by
    intro i hi j hj
    have h := (mem_filter.mp hi).2
    have k := (mem_filter.mp hj).2
    exact K.labels _ _ h.1 h.2 k.1 k.2
  distinguished := by
    intro i hi hr
    obtain ⟨h, hp, hv⟩ := mem_filter.mp hi
    have e := K.unique i hp hv (by omega)
    exact e ▸ h

/-- Transport two ties and the intervening mark through the occurrence.
The core need not itself be localized for this step. -/
private theorem transport {g : Fin (pattern π S).len → Fin π.len}
    (hg : Matches π (pattern π S) g) (into : ∀ i, g i ∈ T)
    (chain : increasing (height G) ≤ pattern π S)
    {p z q : Fin π.len} (hp : p ∈ S) (hz : z ∈ S) (hq : q ∈ S)
    (tp : K.Tie p) (tq : K.Tie q)
    (pl : p < z) (qr : z < q) (fall : π.perm q < π.perm p) (rise : π.perm p < π.perm z) :
    ∃ (t : GateTriple (K.band T)) (a b : Fin S.card),
      S.orderEmbOfFin rfl a = p ∧ S.orderEmbOfFin rfl b = q ∧ t.first = g a ∧ t.last = g b := by
  have get (i : Fin π.len) (hi : i ∈ S) : ∃ a, S.orderEmbOfFin rfl a = i := by
    rw [← Set.mem_range, range_orderEmbOfFin]
    exact hi
  obtain ⟨a, rfl⟩ := get _ hp
  obtain ⟨b, rfl⟩ := get _ hq
  obtain ⟨c, rfl⟩ := get _ hz
  have hf := matches_pattern π S
  have pl' := hg.1 (hf.1.lt_iff_lt.mp pl)
  have qr' := hg.1 (hf.1.lt_iff_lt.mp qr)
  have ta := B.localize hf hg chain K.first K.sep K.last tp.1 tp.2
  have tb := B.localize hf hg chain K.first K.sep K.last tq.1 tq.2
  have ht : g a ∈ (K.band T).tie := mem_filter.mpr ⟨into _, ta⟩
  have hu : g b ∈ (K.band T).tie := mem_filter.mpr ⟨into _, tb⟩
  have eqrow : (K.band T).row (g a) = (K.band T).row (g c) →
      π.perm (g c) < π.perm (g a) := by
    intro h
    change G.row (g a) - K.base = G.row (g c) - K.base at h
    have := K.bounds _ ta.1 ta.2
    have := B.rows pl'.le
    exact G.same _ _ pl' (by omega)
  exact ⟨⟨g a, g c, g b, pl', qr', ht, hu, (hg.2 _ _).mp ((hf.2 _ _).mpr fall),
    (hg.2 _ _).mp ((hf.2 _ _).mpr rise), eqrow,
    Nat.sub_le_sub_right (B.rows pl'.le) _, Nat.sub_le_sub_right (B.rows qr'.le) _⟩,
    a, b, rfl, rfl, rfl, rfl⟩

/-- A covered source containing the distinguished mark forces that same
mark in any target subset admitting the source pattern. -/
theorem survives (cover : K.Covered S) (chain : increasing (height G) ≤ pattern π S)
    (emb : pattern π S ≤ pattern π T) (bit : K.bit ∈ S) : K.bit ∈ T := by
  obtain ⟨e, he⟩ := emb
  have hg := (matches_pattern π T).comp he
  have into (i) : (T.orderEmbOfFin rfl ∘ e) i ∈ T := orderEmbOfFin_mem _ _ _
  have make (a : ℕ) (ha : a < 2) (p) (hp : p ∈ S) (tp : K.Tie p)
      (rp : G.row p = K.base + 2*a) :
      ∃ t : GateTriple (K.band T), ∃ i j : Fin S.card,
        S.orderEmbOfFin rfl i = p ∧ G.row (S.orderEmbOfFin rfl j) = K.base + 2*a + 1 ∧
        t.first = T.orderEmbOfFin rfl (e i) ∧ t.last = T.orderEmbOfFin rfl (e j) := by
    obtain ⟨q, hq, tq, rq⟩ := cover.low a ha
    obtain ⟨z, hz, vz, rz⟩ := cover.chunk a ha
    have later (i) (ti : K.Tie i) : π.perm i < π.perm z := by
      have h := ti.2.trans_lt vz
      rcases lt_trichotomy (π.perm i) (π.perm z) with l | eq | l
      · exact l
      · exact False.elim (h.ne (congrArg B.val (π.perm.injective eq)))
      · exact False.elim (h.not_ge (B.valMono _ _ l))
    have pl := B.rows.reflect_lt (show G.row p < G.row z by omega)
    have qr : z < q := by
      rcases lt_trichotomy z q with h | h | h
      · exact h
      · exact False.elim ((later q tq).ne (congrArg π.perm h.symm))
      · exact False.elim ((later q tq).not_gt (G.same _ _ h (rq.trans rz.symm)))
    obtain ⟨t, i, j, pi, qj, a', b'⟩ := K.transport hg into chain hp hz hq tp tq pl qr
      (K.fall _ _ a tp.1 tp.2 tq.1 tq.2 rp rq) (later _ tp)
    exact ⟨t, i, j, pi, qj ▸ rq, a', b'⟩
  obtain ⟨p, hp, tp, rp⟩ := cover.high
  obtain ⟨x, _, j, _, rj, _, endx⟩ := make 0 (by decide) p hp tp (by simpa)
  obtain ⟨y, i, _, pi, _, starty, _⟩ :=
    make 1 (by decide) K.bit bit ⟨K.bitPos, K.bitVal⟩ K.bitRow
  apply gate_forced x y
  rw [endx, starty]
  apply hg.1
  apply (S.orderEmbOfFin rfl).lt_iff_lt.mp
  apply B.rows.reflect_lt
  rw [pi, K.bitRow, rj]
  omega

variable {l : ℕ}
def bits (gates : Fin l → Gate B) (S : Positions π) : Word l :=
  univ.filter fun i => (gates i).bit ∈ S

/-- Section 8, word lemma, in the form used by the menu construction. -/
theorem word_mono (gates : Fin l → Gate B) (cover : ∀ i, (gates i).Covered S)
    (chain : increasing (height G) ≤ pattern π S) (emb : pattern π S ≤ pattern π T) :
    bits gates S ⊆ bits gates T := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (gates i).survives (cover i) chain emb (mem_filter.mp hi).2⟩

end Gate
end AnchorData
end
end Patterns
