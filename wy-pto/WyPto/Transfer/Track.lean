import WyPto.Transfer.Shifted

/-!
# Following uncut items through all four cases
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)

variable {f : List Nat} {l d j : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it a : Item} {cs : List Item} {r : Ref} {x : Cell}

theorem PhysicalSite.cut_rise (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hn : it.clean = none) (hb : it.cutBottom = true)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    ∃ b y, topIn ctx.result ctx.boundary (d+2) it.target = some (b,y) ∧
      Rise p ctx d it (official x.row) (official y.row) := by
  obtain ⟨r',x',b,y,hr',ht,hk,hl⟩ := h.cut_location h.fresh hit hn hb
  cases Option.some.inj (hr.symm.trans hr')
  obtain ⟨m,z,hm,hmark⟩ := h.asc_node hit hr hv
  have hs := (reached_stable h.last h.source h.run.rootc h.upper hit hr hm).1
  rw [h.source] at hm
  obtain ⟨hz,hz'⟩ := RowLaw.nodeAt_spec hm
  obtain ⟨col,i,ha,hi,hi'⟩ := mem_realNodes_iff.mp hz
  have hread' : Expansion.CellAt p.initial m z := by
    change m = _ at hi'
    rw [hi']; exact ⟨col,ha,hi⟩
  obtain ⟨u,hu,hu'⟩ := hs.same_row h.last hread'
  have heq : u.row = stored (official x.row) := by
    rw [hu',← hz',Classification.stored_official (realNodes_row_one_le p.initial_valid hz)]
  have hy : 1 ≤ y.row := realNodes_row_one_le h.valid (RowLaw.topIn_spec ht).1
  obtain ⟨e,g⟩ := h.movement hmark hu heq (K := official y.row)
    (by rwa [Classification.stored_official hy])
  have hK := Classification.topIn_inRegion ht
  refine ⟨b,y,ht,⟨e,g,?_⟩,Classification.topIn_inRegion hr,hK⟩
  by_contra! hn'
  have hin : inRegion (d+2) it.target (official x.row) = true := by
    rw [RowLaw.inRegion_iff']
    intro i hge
    rw [Row.jump_le_iff.mp g.jump i (by omega)]
    exact RowLaw.inRegion_iff'.mp hK i hge
  exact lt_irrefl _ (hl _ hin)

def Track (p : Preparation f l) (ctx : Context) (d : Nat) (it : Item) : Prop :=
  it.cutBottom = false → Aligned p ctx d it ∨ (it.clean = none ∧ Shifted p ctx d it)

private theorem track_clean
    {C : Row} (hn : it.clean = some C)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs)
    (hb : a.cutBottom = false) :
    it.cutBottom = false ∧ ∃ j, a.source = slot (d+2) it.source j ∧
      a.target = slot (d+2) it.target j ∧ j ≤ (official x.row).coeff d := by
  unfold childItemsO at hc
  simp only [mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,hn,
    pure,Except.pure,show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl] at hc
  split at hc
  · cases Except.ok.inj hc; cases ha
  cases hnode : nodeAt ctx.source ctx.x C with
  | none => simp [hnode,throw,throwThe,MonadExceptOf.throw] at hc
  | some pair =>
    obtain ⟨m,z⟩ := pair
    simp only [hnode] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases Except.ok.inj hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    split_ifs at hb ⊢ <;> try contradiction
    all_goals
      simp only [decide_eq_false_iff_not] at hb
      refine ⟨by simp_all only [Bool.not_eq_true],j,?_,rfl,by omega⟩
      all_goals first | rfl | rw [show j = (official x.row).coeff d by omega]

theorem PhysicalSite.track (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) d it) : Track p ctx d it := by
  induction hit with
  | base hp => exact fun _ => .inl (Aligned.base h.toMarkerContext hp)
  | @child d it a cs hit hc ha ih =>
    intro hb
    obtain ⟨_,v,_,hv,_⟩ := mkAscends_run h.run.top.build
      (topIn ctx.source ctx.rootColumn (d+2) it.source)
    have hc' := hc
    unfold childItemsO at hc
    obtain ⟨⟨q,z⟩,hq⟩ := Option.ne_none_iff_exists'.mp
        (show topIn ctx.source ctx.x (d+2) it.source ≠ none by
          intro hz
          simp only [hz,pure,Except.pure,Except.ok.injEq] at hc
          cases hc; cases ha)
    simp only [hq] at hc
    cases v with
    | false =>
      have hu : it.cutBottom = false := by
        cases he : it.cutBottom with
        | false => rfl
        | true => rw [(h.info hit).asc (.inr (.inr he))] at hv; cases hv
      simp only [mkOracles,hv,bind,Except.bind,Bool.false_eq_true,not_false_eq_true,
        if_true,pure,Except.pure] at hc
      split at hc
      · cases hc
      cases Except.ok.inj hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      rcases ih hu with g | ⟨_,g⟩
      · refine .inl (g.child h.toMarkerContext hit (j := j) rfl rfl ?_)
        intro r x hr hx
        rw [hr,hx] at hv; cases hv
      exact .inr ⟨rfl,g.child (j := j) rfl rfl⟩
    | true =>
      cases hr : topIn ctx.source ctx.rootColumn (d+2) it.source with
      | none => rw [hr] at hv; cases hv
      | some u =>
        obtain ⟨r,x⟩ := u
        rw [hr] at hv
        have below : ∀ a : Item, it.cutBottom = false → ∀ j, a.source = Official.slot (d+2) it.source j →
            a.target = Official.slot (d+2) it.target j → j ≤ (official x.row).coeff d →
            Aligned p ctx (d+1) a := by
          intro a hu j hs ht hj
          rcases ih hu with g | ⟨_,g⟩
          · apply g.child h.toMarkerContext hit hs ht
            intro r' x' hr' _
            cases Option.some.inj (hr.symm.trans hr')
            exact hj
          rw [g.empty] at hr; cases hr
        cases hn : it.clean with
        | some C =>
          obtain ⟨hu,j,hs,ht,hj⟩ := track_clean hn hr hv hc' ha hb
          exact .inl (below _ hu _ hs ht hj)
        | none =>
          simp only [mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,hn,
            pure,Except.pure,show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl] at hc
          generalize heps : (if d+2 = 2 then (1 : Int) else 0) = eps at hc
          have hε : 0 ≤ eps := by split at heps <;> omega
          cases hu : it.cutBottom with
          | false =>
            obtain ⟨K,hg,hK,_,he⟩ := h.fresh_movement hit hn hu hr hv
            have g : Rise p ctx d it (official x.row) K :=
              ⟨⟨_,hg,le_rfl⟩,Classification.topIn_inRegion hr,hK⟩
            unfold liftBy at he
            simp only [hu,Bool.false_eq_true,not_false_eq_true,if_true] at hc
            cases Except.ok.inj hc
            obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
            split_ifs at hb ⊢
            · exact .inl (below _ hu j rfl rfl (by omega))
            · simp only [decide_eq_false_iff_not] at hb
              have hj : j = (official x.row).coeff d := by omega
              subst j
              exact .inl (below _ hu _ rfl rfl le_rfl)
            · have hp := h.positive
              simp only [decide_eq_false_iff_not,ne_eq,hp,not_false_eq_true,true_and] at hb
              refine .inr ⟨rfl,g.shift h.toMarkerContext rfl rfl ?_ ?_⟩ <;> omega
          | true =>
            obtain ⟨b,y,ht,g⟩ := h.cut_rise hit hn hu hr hv
            simp only [hu,not_true_eq_false,if_false,ht,
              show heightOf (d+2) (some (b,y)) = (official y.row).coeff d from rfl] at hc
            cases Except.ok.inj hc
            obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
            split_ifs at hb ⊢
            simp only [decide_eq_false_iff_not] at hb
            refine .inr ⟨rfl,g.shift h.toMarkerContext rfl rfl ?_ ?_⟩ <;> omega

end WyPto.Cmp

#print axioms WyPto.Cmp.PhysicalSite.track
