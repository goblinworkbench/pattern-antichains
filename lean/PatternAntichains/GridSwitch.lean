import PatternAntichains.GridRead
import PatternAntichains.StripTest

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

open AnchorData

theorem Blueprint.gate_label (k : Fin l) {a} : B.allowed (B.gate k) a ↔ a < 2 := by
  have h : (B.gate k).val < l := k.isLt
  have := B.big
  rw [allowed,if_pos h]
  omega

def Blueprint.keyCell (k : Fin l) : Cell :=
  (B.lr (B.gate k)+2*1,B.lcol (B.gate k) 1+B.L)

theorem Blueprint.key_tie (k : Fin l) : B.Ltie (B.gate k) (B.keyCell k) := by
  have := B.pos
  refine ⟨1,(B.gate_label k).mpr (by decide),.inl ⟨rfl,le_rfl,?_,fun _ => rfl⟩⟩
  simp only [keyCell]
  omega

theorem Blueprint.key_exists (k : Fin l) : ∃ p, cell B.M p = B.keyCell k :=
  (cell_range B.M _).mpr (B.mark.mpr (.inr (.inr (.inl ⟨_,B.key_tie k⟩))))

def Blueprint.key (k) := (B.key_exists k).choose

theorem Blueprint.key_eq (k) : cell B.M (B.key k) = B.keyCell k :=
  (B.key_exists k).choose_spec

theorem Blueprint.key_left (k) : B.plan.layout.left (B.gate k) (B.key k) := by
  change B.Zone _ _ (cell B.M (B.key k))
  rw [B.key_eq]
  exact B.left_zone (B.key_tie k)

theorem Blueprint.key_one (k) : B.plan.minus (B.gate k) 1 (B.key k) := by
  apply B.cells.polarity (B.key_left k)
  exact congrArg Prod.fst (B.key_eq k)

theorem Blueprint.only_key {k p} (hp : B.plan.layout.left (B.gate k) p)
    (t : B.plan.minus (B.gate k) 1 p) : p = B.key k := by
  obtain ⟨a,_,d⟩ := B.left_data hp
  have e := Plan.left_name (d.imp_left And.left)
  rw [Plan.left_name (.inl t)] at e
  subst a
  have f := d.resolve_right (fun u => by have := u.1; have := t.1; omega)
  apply cell_injective B.M
  rw [B.key_eq]
  exact Prod.ext t.1 (f.2 ⟨k.isLt,rfl⟩)

def Blueprint.switch (k) : Switch B.plan (B.gate k) where
  bit := B.key k
  atTie := B.key_left k
  one := B.key_one k
  binary _ h := (B.gate_label k).mp (B.named_left h)
  single _ h t := congrArg (col B.M) (B.only_key h t)

def Blueprint.gates (k : Fin l) : Gate B.pieces.bands := B.cells.gate (B.switch k)
def Blueprint.word (S : Positions (top B.M)) := Gate.bits B.gates S

theorem Blueprint.bit_mem (k) (S) : k ∈ B.word S ↔ B.key k ∈ S :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Blueprint.distinct : Function.Injective B.key := by
  intro i j h
  have g := B.key_left i
  rw [h] at g
  have e := B.plan.layout.lsInj
    (show B.plan.layout.ls (B.gate i) = B.plan.layout.ls (B.gate j) by
      have := g.1
      have := (B.key_left j).1
      omega)
  exact Fin.ext (congrArg (@Fin.val m) e)

variable {B} {S : Positions (top B.M)} (H : Strips (B.L/2) B.M S)
include H

theorem Blueprint.minus_hit {i a} (h : B.allowed i a) (k : ¬ B.special i a) :
    ∃ p ∈ S, B.plan.layout.left i p ∧ B.plan.minus i a p := by
  obtain ⟨p,hp,r,u,v⟩ := H.across (B.lr i+2*a) (B.lcol i a+B.L) (b := B.L) (by omega)
    fun c l w => B.mark.mpr (.inr (.inr (.inl ⟨i,a,h,.inl
      ⟨rfl,l,show c < B.lcol i a+2*B.L by omega,fun g => (k g).elim⟩⟩)))
  have w : col B.M p < B.lcol i a + 2*B.L := by omega
  exact ⟨p,hp,B.lzone h.1 (.inl r) ⟨by change _ ≤ col B.M p; omega,w⟩,r,u,w⟩

theorem Blueprint.plus_hit {i a} (h : B.allowed i a) :
    ∃ p ∈ S, B.plan.layout.left i p ∧ B.plan.plus i a p := by
  obtain ⟨p,hp,r,u,v⟩ := H.across (B.lr i+2*a+1) (B.lcol i a) (b := B.L) (by omega)
    fun _ l w => B.mark.mpr (.inr (.inr (.inl ⟨i,a,h,.inr ⟨rfl,l,w⟩⟩)))
  exact ⟨p,hp,B.lzone h.1 (.inr r) ⟨u,by change col B.M p < _; omega⟩,r,u,v⟩

theorem Blueprint.right_iff (j b) :
    (B.plan.table S).right j b ↔ b < B.D ∧ b ∈ B.right j := by
  constructor
  · rintro ⟨⟨p,_,h,t⟩,_⟩
    have := B.named_right h
    rwa [Plan.right_label (.inl t)] at this
  rintro ⟨hb,m⟩
  constructor
  · obtain ⟨p,hp,r,u,v⟩ := H.across (B.rrow j b) (B.rcol j b) (b := B.L) (by omega)
      fun _ l w => B.mark.mpr (.inr (.inr (.inr (.inl ⟨j,b,hb,m,.inl ⟨rfl,l,w⟩⟩))))
    have t : B.Rtie j (cell B.M p) := ⟨b,hb,m,.inl ⟨r,u,v⟩⟩
    exact ⟨p,hp,B.right_zone t,r,u,v⟩
  obtain ⟨p,hp,r,u,v⟩ := H.across (B.rrow j b+1) (B.single j b+1) (b := B.L) (by omega)
    fun c l w => B.mark.mpr (.inr (.inr (.inr (.inl ⟨j,b,hb,m,.inr
      ⟨rfl,l,show c ≤ B.single j b+B.L by omega⟩⟩))))
  have f : col B.M p ≤ B.single j b+B.L := by omega
  have t : B.Rtie j (cell B.M p) := ⟨b,hb,m,.inr ⟨r,u,f⟩⟩
  exact ⟨p,hp,B.right_zone t,r,u,f⟩

theorem Blueprint.left_iff (i a) :
    (B.plan.table S).left i a ↔ B.allowed i a ∧ (B.special i a → ∃ k ∈ B.word S, i = B.gate k) := by
  constructor
  · rintro ⟨⟨p,hp,h,t⟩,_⟩
    have v := B.named_left h
    rw [Plan.left_name (.inl t)] at v
    refine ⟨v,?_⟩
    rintro ⟨g,rfl⟩
    let k : Fin l := ⟨i.val,g⟩
    exact ⟨k,(B.bit_mem k S).mpr (B.only_key (k := k) h t ▸ hp),rfl⟩
  rintro ⟨h,k⟩
  refine ⟨?_,plus_hit H h⟩
  by_cases t : B.special i a
  · obtain ⟨z,hz,rfl⟩ := k t
    rw [t.2]
    exact ⟨_,(B.bit_mem z S).mp hz,B.key_left z,B.key_one z⟩
  exact minus_hit H h t

end
end Patterns.Array
