import WyPto.Transfer.Boundary
import WyPto.Total.Order

/-!
# Success of the marker recursion on weak prefixes

When the marker test succeeds, the children are a prefix of the official
children, so they inherit the official invariants. When the test fails,
the children are plain and each keeps its own slot.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Official.Recon.CutPredMD
open OmegaY.Official.Classification.Proofs.ChainCorr.Inner
open OmegaY.Expansion (Preparation)
open WyPto.Total (Marked ItemInv BoundaryOK)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {ctx : Context}
  {it a : Item} {cs : List Item}

structure TreeInfo (ctx : Context) (d : Nat) (it : Item) : Prop where
  inv : ItemInv ctx d it
  gap : GapInv ctx d it
  cleanTop : ∀ C, it.clean = some C → RootTop ctx d it C
  zero : Total.ZeroInv d it
  cutOne : d = 1 → it.cutBottom = true → it.clean.isSome
  asc : Marked it → mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true

private theorem TreeInfo.plain (h : TreeInfo ctx (d+2) it) (hu : ¬ Marked it) (j : Nat) :
    TreeInfo ctx (d+1) ⟨slot (d+2) it.source j,slot (d+2) it.target j,none,0,false⟩ := by
  have hp : it.clean = none := by
    cases he : it.clean with
    | none => rfl
    | some C => exact False.elim (hu (.inl (by simp [he])))
  have hc : it.cutBottom = false := by
    cases he : it.cutBottom with
    | false => rfl
    | true => exact False.elim (hu (.inr (.inr he)))
  refine ⟨⟨fun _ he => by (cases he), fun hm => by simp [Marked] at hm, fun he => by cases he⟩,
    ⟨fun _ _ => ?_, fun _ he => by cases he⟩, (fun _ he => by cases he),
    fun _ => Total.zslot (h.zero hc) id, (fun _ he => by cases he), fun hm => by simp [Marked] at hm⟩
  rcases h.gap.plain hp hc with hs | hn
  · exact .inl (sameRegion_slot hs rfl rfl)
  · exact .inr (noRoot_slot hn rfl)

private theorem WeakContext.info_child (h : WeakContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hi : TreeInfo ctx (d+2) it)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs) :
    TreeInfo ctx (d+1) a := by
  have hb := h.boundary hit hi.gap hi.asc
  have hbuild := h.run.top.build
  obtain ⟨_,b,_,hm,_⟩ := mkAscends_run hbuild (topIn ctx.source ctx.rootColumn (d+2) it.source)
  cases b with
  | false =>
    have hu : ¬ Marked it := fun hmark => by rw [hi.asc hmark] at hm; cases hm
    unfold childItemsO at hc
    simp only [mkOracles, hm, bind, Except.bind, Bool.false_eq_true, not_false_eq_true,
      if_true, pure, Except.pure] at hc
    split at hc
    · cases Except.ok.inj hc; cases ha
    · split at hc
      · cases hc
      · cases Except.ok.inj hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
        exact hi.plain hu j
  | true =>
    obtain ⟨co,ho,_⟩ := Total.childItems_run hbuild h.run.xgt hi.inv.1 hi.inv.2.1 hi.inv.2.2 hb
    have hpre := childItemsO_prefix hbuild (fun bm bo hbm hbo => by
      rw [hm] at hbm
      rw [mkAscends_imp hm] at hbo
      cases hbm; cases hbo; rfl) hc (by rw [childItemsO_off]; exact ho)
    have hao := hpre.subset ha
    refine ⟨Total.childItems_inv ho hi.inv hb a hao, gapInv_child hbuild hi.gap ho hao, ?_,
      Total.childItems_zero ho hi.zero a hao, ?_, ?_⟩
    · intro C hC
      obtain ⟨r,x,ht,_,he⟩ := Total.childItems_marked ho a hao (.inl (by simp [hC]))
      refine ⟨r,x,by rw [he,topIn_slot ht],?_⟩
      rcases Total.childItems_cleanVal ho a hao C hC with ⟨r',x',ht',hr⟩ | hc'
      · cases Option.some.inj (ht.symm.trans ht')
        exact hr.symm
      · obtain ⟨_,_,ht',hr⟩ := hi.cleanTop _ hc'
        cases Option.some.inj (ht.symm.trans ht')
        exact hr
    · intro hd
      have : d = 0 := by omega
      subst d
      exact Total.childItems_cutOne ho a hao
    intro hmark
    obtain ⟨r,x,ht,_,he⟩ := Total.childItems_marked ho a hao hmark
    rw [he,topIn_slot ht]
    rwa [ht] at hm

theorem WeakContext.info (h : WeakContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) d it) : TreeInfo ctx d it := by
  induction hit with
  | base hp =>
    have hinv := Total.lowerItems_inv ctx _ _ hp
    have hgap := gapInv_of_reached h.run.top.build (.root hp)
    obtain ⟨_,_,_,_,he⟩ := RowLaw.mem_lowerItems hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨hinv,hgap,(fun _ he => by cases he), (fun _ h => h), (fun _ he => by cases he), ?_⟩
    simp [Marked]
  | child hit hc ha ih => exact h.info_child hit ih hc ha

theorem WeakContext.children_run (h : WeakContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) :
    ∃ cs, childItemsO mkOracles ctx (d+2) it = .ok cs := by
  have hi := h.info hit
  have hb := h.boundary hit hi.gap hi.asc
  obtain ⟨_,b,_,hm,_⟩ := mkAscends_run h.run.top.build
    (topIn ctx.source ctx.rootColumn (d+2) it.source)
  unfold childItemsO
  dsimp only
  split
  · exact ⟨[],rfl⟩
  · cases b with
    | false =>
      have hu : ¬ Marked it := fun hmark => by rw [hi.asc hmark] at hm; cases hm
      simp only [mkOracles, hm, bind, Except.bind, Bool.false_eq_true, not_false_eq_true,
        if_true, if_neg (show ¬ (it.clean.isSome ∨ it.offset ≠ 0 ∨ it.cutBottom) from hu)]
      exact ⟨_,rfl⟩
    | true =>
      simp only [mkOracles,hm,bind,Except.bind,not_true_eq_false,if_false]
      cases he : it.clean with
      | none =>
        dsimp only
        split <;> exact ⟨_,rfl⟩
      | some C =>
        obtain ⟨m,x,hn,hs,hmem⟩ := h.clean hit he
        obtain ⟨g,hg⟩ := WyPto.Mountain.markerGen_of_bucket p hmem
        have hx : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
        have hgen : mkGenerations ctx.source ctx.rootColumn (ctx.x+1) m 0 = .ok (0+g) := by
          rw [h.source,h.run.rootc]
          exact (markerGen_run hg h.last hs (by omega) 0).2
        have ok : ¬ (¬it.cutBottom ∧
            ((topIn ctx.result ctx.boundary (d+2) it.target).isNone ∨ it.offset ≠ 0)) := by
          rintro ⟨hcut,hbad⟩
          have hcb : it.cutBottom = false := by simpa using hcut
          have hcl : it.clean.isSome := by simp [he]
          obtain ⟨b,hb',_⟩ := hb hcl hcb
          simp [hb',hi.inv.2.2 hcl hcb] at hbad
        simp only [hn, pure, Except.pure, hgen, if_neg ok]
        exact ⟨_,rfl⟩

theorem WeakContext.item_run (h : WeakContext p ctx) :
    ∀ d it, Reach ctx (official p.lastTop.row) d it →
      ∃ es, runItemO (bucketOracles p) ctx d it = .ok es
  | 0, _, _ => ⟨[],rfl⟩
  | 1, _, hit => ⟨_,h.leaf_bucket hit⟩
  | d+2, it, hit => by
    obtain ⟨cs,hc⟩ := h.children_run hit
    have hr : ∀ a ∈ cs, Total.Run (runItemO (bucketOracles p) ctx (d+1) a) (fun _ => True) := by
      intro a ha
      obtain ⟨es,he⟩ := h.item_run (d+1) a (.child hit hc ha)
      exact ⟨es,he,trivial⟩
    obtain ⟨vs,hv,_⟩ := Total.run_mapM _ _ hr
    rw [runItemO, ← h.children hit, hc]
    exact ⟨vs.flatten, by simp [bind, Except.bind, hv, pure, Except.pure]⟩

theorem WeakContext.lower_run (h : WeakContext p ctx) : ∃ vs, lowerRun p ctx = .ok vs := by
  apply Total.run_ok (P := fun _ => True)
  apply Total.run_mapM
  intro z hz
  obtain ⟨es,he⟩ := h.item_run z.1 z.2 (.base hz)
  exact ⟨es,he,trivial⟩

theorem lower_marker_total {X m : Nat} {c : Column}
    (hl : 1 < l) (hx : f.length < X) (hc : (p.spliceMountain hl m)[X]? = some c) :
    let ctx := ctxAt p.initial p.root.column f.length ((p.spliceMountain hl m).extract 0 X) X
    ∃ vs, lowerRun p ctx = .ok vs :=
  (weakContext_of_splice hl hx hc).lower_run

end WyPto.Cmp

#print axioms WyPto.Cmp.WeakContext.children_run
#print axioms WyPto.Cmp.lower_marker_total
