import WyPto.Transfer.CleanSlots

/-!
# The two ways of entering a clean item

The last slot of an ascending item has its own recursion. It keeps
both top nodes, even when their slot indices no longer agree.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Official.Classification.Proofs.ChainCorr.Inner
open OmegaY.Expansion (Preparation)

variable {f : List Nat} {l d j : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it a : Item} {cs : List Item} {C : Row} {r b : Ref} {x y : Cell}

theorem TargetRow.unique {u v : Row} (hu : TargetRow p ctx C u) (hv : TargetRow p ctx C v) :
    u = v := by
  obtain ⟨s,hs,he⟩ := hu
  obtain ⟨t,ht,hf⟩ := hv
  cases Except.ok.inj (hs.symm.trans ht)
  exact Except.ok.inj (he.symm.trans hf)

def liftBy (ctx : Context) (d : Nat) (it : Item) (C : Row) : Int :=
  ((heightOf (d+2) (topIn ctx.source ctx.lastColumn (d+2) it.source) : Int)
    - C.coeff d) * ctx.block

/-- Boundary statement needed only at the first lift. -/
def FreshHeight (p : Preparation f l) (ctx : Context) : Prop :=
  ∀ d it, Reach ctx (official p.lastTop.row) (d+2) it → it.clean = none →
    it.cutBottom = false → ∀ r x, topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x) →
    mkAscends ctx (some (r,x)) = .ok true →
    let C := official x.row
    ∃ b y, topIn ctx.result ctx.boundary (d+2) it.target = some (b,y) ∧
      TargetRow p ctx C y.row ∧ 0 < liftBy ctx d it C ∧
      ((official y.row).coeff d : Int) = C.coeff d + liftBy ctx d it C

def CutLocation (p : Preparation f l) (ctx : Context) (d : Nat) (it : Item) : Prop :=
  ∃ r x b y, topIn ctx.source ctx.rootColumn d it.source = some (r,x) ∧
    topIn ctx.result ctx.boundary d it.target = some (b,y) ∧
    TargetRow p ctx (official x.row) y.row ∧
    ∀ z, inRegion d it.target z = true → official x.row < z

def Entry (p : Preparation f l) (ctx : Context) (d : Nat) (a : Item) : Prop :=
  match a.clean with
  | none => a.cutBottom = true → CutLocation p ctx d a
  | some C => (a.cutBottom = true → Cost ctx a.target 0) ∧ CleanBand p ctx d a C

private theorem cut_entry
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hb : topIn ctx.result ctx.boundary (d+2) it.target = some (b,y))
    (ht : TargetRow p ctx (official x.row) y.row)
    (hl : ∀ z, inRegion (d+1) (slot (d+2) it.target ((official y.row).coeff d)) z = true →
      official x.row < z) :
    CutLocation p ctx (d+1) ⟨slot (d+2) it.source ((official x.row).coeff d),
      slot (d+2) it.target ((official y.row).coeff d),none,0,true⟩ :=
  ⟨r,x,b,y,topIn_slot hr,topIn_slot hb,ht,hl⟩

private theorem CopySite.clean_entry (h : CopySite p ctx c)
    (hb : topIn ctx.result ctx.boundary (d+2) it.target = some (b,y))
    (ht : TargetRow p ctx C y.row)
    (ha : a.target = Official.slot (d+2) it.target j) (he : a.clean = some C)
    (hj : j < (official y.row).coeff d + (if d = 0 then 1 else 0))
    (hl : a.cutBottom = true → ∀ z, inRegion (d+1) a.target z = true → C < z) :
    Entry p ctx (d+1) a := by
  rw [Entry,he]
  have hle : j ≤ (official y.row).coeff d := by split at hj <;> omega
  refine ⟨fun _ => ha.symm ▸ h.slot hb hle,?_⟩
  intro z hz
  refine ⟨fun hc => hl hc z hz,?_⟩
  intro κ hk
  rw [hk.unique ht, ← Classification.stored_official
    (show 1 ≤ y.row from realNodes_row_one_le h.valid (RowLaw.topIn_spec hb).1)]
  apply Classification.stored_mono
  rw [ha] at hz
  have hy := RowLaw.inRegion_slot_iff.mpr ⟨Classification.topIn_inRegion hb,rfl⟩
  rcases hle.lt_or_eq with lt | eq
  · exact (slot_region_lt (d := d+2) (by omega) lt hz hy).le
  have hd : d = 0 := by split at hj <;> omega
  subst d
  rw [eq] at hz
  exact le_of_eq ((RowLaw.inRegion_one_iff.mp hz).trans (RowLaw.inRegion_one_iff.mp hy).symm)

private theorem above_slot {S : Row} (hi : inRegion (d+2) S C = true)
    (hj : C.coeff d < j) (z : Row) (hz : inRegion (d+1) (slot (d+2) S j) z = true) :
    C < z := by
  obtain ⟨hin,hc⟩ := RowLaw.inRegion_slot_iff.mp hz
  exact (RowLaw.lt_slot_of_inRegion hi hj).trans_le (RowLaw.slot_le_of_inRegion hin hc.ge)

private theorem CopySite.plain_entry (h : CopySite p ctx c) (hf : FreshHeight p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) (hn : it.clean = none)
    (hcut : it.cutBottom = true → CutLocation p ctx (d+2) it)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs) :
    Entry p ctx (d+1) a := by
  have hi := h.info hit
  obtain ⟨_,v,_,hv,_⟩ := mkAscends_run h.run.top.build
    (topIn ctx.source ctx.rootColumn (d+2) it.source)
  unfold childItemsO at hc
  obtain ⟨⟨q,z⟩,hq⟩ := Option.ne_none_iff_exists'.mp (show topIn ctx.source ctx.x (d+2) it.source ≠ none by
    intro hz
    simp only [hz,pure,Except.pure,Except.ok.injEq] at hc
    cases hc; cases ha)
  simp only [hq] at hc
  cases v with
  | false =>
    simp only [mkOracles,hv,bind,Except.bind,Bool.false_eq_true,not_false_eq_true,
      if_true,pure,Except.pure] at hc
    split at hc
    · cases hc
    cases Except.ok.inj hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    simp [Entry]
  | true =>
    cases hr : topIn ctx.source ctx.rootColumn (d+2) it.source with
    | none => rw [hr] at hv; cases hv
    | some u =>
      obtain ⟨r,x⟩ := u
      rw [hr] at hv
      simp only [mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,hn,
        pure,Except.pure,show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl] at hc
      generalize heps : (if d+2 = 2 then (1 : Int) else 0) = eps at hc
      cases hb : it.cutBottom with
      | false =>
        obtain ⟨b,y,ht,hk,hpos,he⟩ := hf _ _ hit hn hb _ _ hr hv
        have hin : inRegion (d+2) it.target (official x.row) = true := by
          rcases hi.gap.plain hn hb with hs | hno
          · rw [RowLaw.inRegion_iff']
            intro i hi
            rw [RowLaw.inRegion_iff'.mp (Classification.topIn_inRegion hr) i hi]
            exact hs i hi
          · rw [CutPredMD.NoRoot,hr] at hno; cases hno
        simp only [hb,Bool.false_eq_true,not_false_eq_true,if_true] at hc
        cases Except.ok.inj hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
        unfold liftBy at he hpos
        split
        · simp [Entry]
        split
        · apply h.clean_entry (it := it) (j := j) ht hk rfl rfl
          · split_ifs at heps ⊢ <;> omega
          · intro hj
            exact above_slot hin (of_decide_eq_true hj)
        simp only [Entry,decide_eq_true_eq]
        rintro ⟨_,hj⟩
        have heq : j = (official y.row).coeff d := by omega
        have heq' : ((j : Int) - ((heightOf (d+2)
            (topIn ctx.source ctx.lastColumn (d+2) it.source) : Int) -
            (official x.row).coeff d) * ctx.block).toNat = (official x.row).coeff d := by
          omega
        rw [heq',heq]
        exact cut_entry hr ht hk (above_slot hin (by omega))
      | true =>
        obtain ⟨r',x',b,y,hr',ht,hk,hl⟩ := hcut hb
        cases Option.some.inj (hr.symm.trans hr')
        simp only [hb,not_true_eq_false,if_false,ht,show heightOf (d+2) (some (b,y)) = (official y.row).coeff d from rfl] at hc
        cases Except.ok.inj hc
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
        simp only [List.mem_filter,decide_eq_true_eq] at hj
        split
        · apply h.clean_entry (it := it) (j := j - (official x.row).coeff d) ht hk rfl rfl
          · split_ifs at heps ⊢ <;> omega
          · exact fun _ z hz => hl z (RowLaw.inRegion_slot_iff.mp hz).1
        simp only [Entry,decide_eq_true_eq]
        intro he
        rw [he,Nat.add_sub_cancel_left,Nat.add_sub_cancel_right]
        exact cut_entry hr ht hk (fun z hz => hl z (RowLaw.inRegion_slot_iff.mp hz).1)

private theorem no_plain_cut (hn : it.clean = some C)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs)
    (he : a.clean = none) : a.cutBottom = false := by
  unfold childItemsO at hc
  simp only [hn,Option.isSome_some,true_or,if_true,bind,Except.bind,pure,Except.pure] at hc
  split at hc
  · cases Except.ok.inj hc; cases ha
  repeat
    first | contradiction | split at hc
  all_goals
    cases Except.ok.inj hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    try split_ifs at he ⊢
    first | rfl | cases he

theorem CopySite.cut_location (h : CopySite p ctx c) (hf : FreshHeight p ctx)
    (hit : Reach ctx (official p.lastTop.row) d it) (hn : it.clean = none)
    (hb : it.cutBottom = true) : CutLocation p ctx d it := by
  induction hit with
  | base hp =>
    obtain ⟨_,_,_,_,he⟩ := RowLaw.mem_lowerItems hp
    cases he; cases hb
  | @child d it a cs hit hc ha ih =>
    cases he : it.clean with
    | some C => rw [no_plain_cut he hc ha hn] at hb; cases hb
    | none =>
      have he' := h.plain_entry hf hit he (ih he) hc ha
      rw [Entry,hn] at he'
      exact he' hb

theorem CopySite.clean_start (h : CopySite p ctx c) (hf : FreshHeight p ctx) :
    CleanStart p ctx := by
  intro d it hit hn cs hc a ha C he
  have hh := h.plain_entry hf hit hn (h.cut_location hf hit hn) hc ha
  rw [Entry,he] at hh
  exact hh

end WyPto.Cmp

#print axioms WyPto.Cmp.CopySite.clean_start
