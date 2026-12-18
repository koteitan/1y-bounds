import WyPto.Transfer.ActualColumn

/-!
# Leaf comparisons at clean images and at the bottom
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation BucketMem weakParent)

variable {f : List Nat} {l : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {m : Ref} {x : Cell} {C : Row}

/-- An individual instance of the leaf comparison. -/
def LeafAt (p : Preparation f l) (ctx : Context) (c : Column) (it : Item) : Prop :=
  ∀ k, (it.target,k) ∈ labels c ↔
    ∃ m x, nodeAt ctx.source ctx.x it.source = some (m,x) ∧
      emitCode ctx ⟨it.target,leafParent p ctx it x⟩ = k

theorem ActualColumn.label_unique (h : ActualColumn p ctx c) {k j : Nat}
    (hk : (C,k) ∈ labels c) (hj : (C,j) ∈ labels c) : k = j := by
  have hs := h.ordered
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
  obtain ⟨t,ht,he'⟩ := List.mem_iff_getElem.mp hj
  rw [List.pairwise_iff_getElem] at hs
  rcases lt_trichotomy i t with hlt | rfl | hlt
  · have := hs i t hi ht hlt
    rw [he, he'] at this
    exact absurd this (lt_irrefl C)
  · exact (Prod.mk.inj (he.symm.trans he')).2
  · have := hs t i ht hi hlt
    rw [he, he'] at this
    exact absurd this (lt_irrefl C)

theorem ActualColumn.leaf_iff (h : ActualColumn p ctx c)
    (hn : nodeAt ctx.source ctx.x it.source = some (m,x)) :
    LeafAt p ctx c it ↔
      (it.target, emitCode ctx ⟨it.target,leafParent p ctx it x⟩) ∈ labels c := by
  constructor
  · exact fun hl => (hl _).mpr ⟨m,x,hn,rfl⟩
  · intro he k
    constructor
    · exact fun hk => ⟨m,x,hn,h.label_unique he hk⟩
    · rintro ⟨m',x',hn',rfl⟩
      cases Option.some.inj (hn.symm.trans hn')
      exact he

theorem WeakContext.clean_source (h : WeakContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) 1 it) (he : it.clean = some C) :
    it.source = C := by
  obtain ⟨r,x,ht,hr⟩ := (h.info hit).cleanTop _ he
  have hin := Classification.topIn_inRegion ht
  rw [RowLaw.inRegion_one_iff] at hin
  exact hin.symm.trans hr

theorem ActualColumn.clean_image (h : ActualColumn p ctx c)
    (hit : Reach ctx (official p.lastTop.row) 1 it)
    (he : it.clean = some C) (hb : it.cutBottom = false) : LeafAt p ctx c it := by
  obtain ⟨m,x,hn,hs,hm⟩ := h.clean hit he
  have hsrc := h.clean_source hit he
  have ht : it.target = C := by
    apply Eq.symm
    rw [← RowLaw.inRegion_one_iff, Classification.inRegion_iff]
    intro k hk
    rw [← hsrc]
    exact (h.info hit).gap.clean C he hb k hk
  have hn' : nodeAt ctx.source ctx.x it.source = some (m,x) := hsrc.symm ▸ hn
  obtain ⟨q,hq⟩ := h.left hn
  apply (h.leaf_iff hn').mpr
  simpa [leafParent,he,hb,hn,hq,ht,emitCode,parentNumber,RL] using h.marker hn hs hm

theorem ActualColumn.bottom (h : ActualColumn p ctx c) :
    (0,ctx.result.size) ∈ labels c := by
  obtain ⟨_,A,hb,hc⟩ := h.built
  obtain ⟨hX,he⟩ := Array.getElem?_eq_some_iff.mp hc
  obtain ⟨y,hy,hr,hl,_⟩ := bottom_node hb hX
  rw [he] at hy
  have hz : 0 < ctx.result.size := by have := h.run.xgt; rw [h.run.size]; omega
  have hm := h.label hy hr.ge
  simp only [cellLabel,hr,RL,parentNumber,hl,if_neg hz.ne',
    id_eq,Nat.sub_add_cancel hz] at hm
  exact hm

theorem ActualColumn.implicit_bottom (h : ActualColumn p ctx c)
    (hit : Reach ctx (official p.lastTop.row) 1 it)
    (he : it.clean = none) (hz : it.source = 0) : LeafAt p ctx c it := by
  have hi := h.info hit
  have hb : it.cutBottom = false := by
    by_contra! hh
    have := hi.cutOne rfl (by simpa using hh)
    simp [he] at this
  have ht : 0 = it.target := RowLaw.inRegion_one_iff.mp
    (hi.zero hb (RowLaw.inRegion_one_iff.mpr hz.symm))
  have hx : ctx.x < ctx.source.size := by
    have := h.run.xle
    have := h.run.last
    have := h.run.xgt
    omega
  obtain ⟨x,hx',_⟩ := nodeAt_zero h.run.top.build hx
  rw [← hz] at hx'
  apply (h.leaf_iff hx').mpr
  simpa [leafParent,he,hz,← ht,emitCode] using h.bottom

/-- For cut copies only the target label of the gap remains to check. -/
theorem ActualColumn.clean_cut_iff (h : ActualColumn p ctx c)
    (hit : Reach ctx (official p.lastTop.row) 1 it)
    (he : it.clean = some C) (hb : it.cutBottom = true) :
    LeafAt p ctx c it ↔ ∀ m x q, nodeAt ctx.source ctx.x C = some (m,x) →
      weakParent p.reduced m = .ok (some q) →
      (it.target,q.column + ctx.width * ctx.block + 1) ∈ labels c := by
  obtain ⟨m,x,q,hn,hw,hq,_⟩ := h.clean_parent hit he
  have hn' : nodeAt ctx.source ctx.x it.source = some (m,x) := (h.clean_source hit he).symm ▸ hn
  rw [h.leaf_iff hn']
  have heq : emitCode ctx ⟨it.target,leafParent p ctx it x⟩ =
      q.column + ctx.width * ctx.block + 1 := by
    simp [leafParent,he,hb,hn,hw,emitCode,shiftParent,h.run.rootc,hq]
  rw [heq]
  constructor
  · intro hm m' x' q' hn'' hw'
    cases Option.some.inj (hn.symm.trans hn'')
    cases Option.some.inj (Except.ok.inj (hw.symm.trans hw'))
    exact hm
  · exact fun H => H _ _ _ hn hw

end WyPto.Cmp
#print axioms WyPto.Cmp.ActualColumn.clean_image
#print axioms WyPto.Cmp.ActualColumn.implicit_bottom
#print axioms WyPto.Cmp.ActualColumn.clean_cut_iff
