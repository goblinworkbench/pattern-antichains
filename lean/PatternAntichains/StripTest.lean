import PatternAntichains.GlobalMarks

namespace Patterns.Array
open Finset Marked Encoding
open scoped Classical
noncomputable section

variable {m n l : ℕ} (B : Blueprint m n l)

def slide (o : Bool) (z : Cell) (i : ℕ) : Cell :=
  if o then (z.1+i,z.2) else (z.1,z.2+i)

def Strips (q : ℕ) (M : Finset Cell) (S : Positions (top M)) :=
  ∀ o z, (∀ i < q, slide o z i ∈ M) →
    ∃ p ∈ S, ∃ i < q, cell M p = slide o z i

variable {q : ℕ} {M : Finset Cell} {S : Positions (top M)}

theorem strips_full (hq : 0 < q) : Strips q M univ := by
  intro o z h
  obtain ⟨p,e⟩ := (cell_range M _).mpr (h 0 hq)
  exact ⟨p,mem_univ _,0,hq,e⟩

theorem Strips.across (H : Strips q M S) (r a : ℕ) {b} (hb : q ≤ b)
    (f : ∀ c, a ≤ c → c < a+b → (r,c) ∈ M) :
    ∃ p ∈ S, row M p = r ∧ a ≤ col M p ∧ col M p < a+b := by
  obtain ⟨p,hp,i,hi,e⟩ := H false (r,a) fun i hi => f (a+i) (by omega) (by omega)
  change cell M p = (r,a+i) at e
  refine ⟨p,hp,congrArg Prod.fst e,?_⟩
  have : col M p = a+i := congrArg Prod.snd e
  omega

theorem Strips.down (H : Strips q M S) (c a : ℕ) {b} (hb : q ≤ b)
    (f : ∀ r, a ≤ r → r < a+b → (r,c) ∈ M) :
    ∃ p ∈ S, col M p = c ∧ a ≤ row M p ∧ row M p < a+b := by
  obtain ⟨p,hp,i,hi,e⟩ := H true (a,c) fun i hi => f (a+i) (by omega) (by omega)
  change cell M p = (a+i,c) at e
  refine ⟨p,hp,congrArg Prod.snd e,?_⟩
  have : row M p = a+i := congrArg Prod.fst e
  omega

theorem Blueprint.rect_mark {t u r c} (ht : t ∈ B.diag) (hu : u ∈ B.diag)
    (eq : B.idx t = B.idx u) (pair : t = u ∨ t.r+t.height = u.r ∨ u.r+u.height = t.r)
    (hr : t.onRow r) (hc : u.onCol c) : (r,c) ∈ B.M :=
  B.mark.mpr (.inl (.inr ⟨t,ht,u,hu,eq,pair,hr,hc⟩))

theorem Blueprint.tile_mark {t r c} (ht : t ∈ B.diag)
    (hr : t.onRow r) (hc : t.onCol c) : (r,c) ∈ B.M :=
  B.rect_mark ht ht rfl (.inl rfl) hr hc

variable {B} {U : Positions (top B.M)} (H : Strips (B.L/2) B.M U)
include H

theorem Blueprint.row_filled {r b} (hr : Band B.last (B.X.code r)) (e : B.End b) :
    RowAt B.M U r (fun c => B.Y.code c = 2*b) := by
  obtain ⟨t,ht,i,j⟩ := B.box_row hr b
  obtain ⟨_,w,_,k⟩ := B.box_codes e ht
  obtain ⟨p,hp,a,u,v⟩ := H.across r t.c (b := t.width) (by omega) fun c l f =>
    B.mark.mpr (.inr (.inl ⟨b,e,.inr ⟨t,ht,i,j,l,f⟩⟩))
  exact ⟨p,hp,a,k _ ⟨u,v⟩⟩

theorem Blueprint.col_filled {c b} (hc : Band B.last (B.Y.code c)) (e : B.End b) :
    ColAt B.M U c (fun r => B.X.code r = 2*b) := by
  have hl := (B.end_dim e).1
  have f := B.rlevel (B.end_valid e)
  obtain ⟨p,hp,a,u,v⟩ := H.down c (B.r b) (b := B.height b) (by omega) fun r l h =>
    B.mark.mpr (.inr (.inl ⟨b,e,.inl ⟨(f r).mpr ⟨l,h⟩,hc⟩⟩))
  exact ⟨p,hp,a,(f _).mpr ⟨u,v⟩⟩

theorem Blueprint.hits : Hits B.tiles U where
  rowStrip t h r hr := by
    have a := (B.tile_size h).1
    have w := B.tiles.wide t h
    obtain ⟨p,hp,x,u,v⟩ := H.across r t.c (b := t.height) (by omega) fun _ l f =>
      B.tile_mark h hr ⟨l,by omega⟩
    obtain ⟨z,hz,y,i,j⟩ := H.across r (t.c+t.width-t.height) (b := t.height) (by omega)
      fun _ l f => B.tile_mark h hr ⟨by omega,by omega⟩
    exact ⟨⟨p,hp,x,u,v⟩,z,hz,y,by omega,by omega⟩
  colStrip t h c hc := by
    have a := (B.tile_size h).1
    obtain ⟨p,hp,x,u,v⟩ := H.down c t.r (b := t.height/2) (by omega) fun _ l f =>
      B.tile_mark h ⟨l,by omega⟩ hc
    obtain ⟨z,hz,y,i,j⟩ := H.down c (t.r+t.height-t.height/2) (b := t.height/2) (by omega)
      fun _ l f => B.tile_mark h ⟨by omega,by omega⟩ hc
    exact ⟨⟨p,hp,x,u,v⟩,z,hz,y,by omega,by omega⟩
  rowFill _ _ h := ⟨row_filled H h (.inl rfl),row_filled H h (.inr rfl)⟩
  colFill _ _ h := ⟨col_filled H h (.inl rfl),col_filled H h (.inr rfl)⟩
  endFill t h e c hc := by
    obtain ⟨d,hd,k⟩ := B.box_col e (B.col_code h _ hc)
    obtain ⟨a,_,f,_⟩ := B.box_codes e hd
    obtain ⟨p,hp,x,u,v⟩ := H.down c d.r (b := d.height) (by omega) fun _ l g =>
      B.mark.mpr (.inr (.inl ⟨_,e,.inr ⟨d,hd,l,g,k⟩⟩))
    exact ⟨p,hp,x,f _ ⟨u,v⟩⟩
  off t ht u hu et eu adj := by
    have eq : B.idx t = B.idx u := et.trans eu.symm
    have a := (B.tile_size ht).1
    have b := (B.tile_size hu).1
    constructor
    · intro c hc
      exact H.down c u.r (b := u.height) (by omega) fun _ l g =>
        B.rect_mark hu ht eq.symm (.inr (.inr adj)) ⟨l,g⟩ hc
    intro c hc
    exact H.down c t.r (b := t.height) (by omega) fun _ l g =>
      B.rect_mark ht hu eq (.inr (.inl adj)) ⟨l,g⟩ hc

end
end Patterns.Array
