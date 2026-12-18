import WyPto.Transfer.Entry
import WyPto.Mountain.Band

/-!
# A fresh ascending item uses the maximal band of its root

The root slot cannot pass to an uncut plain child. Thus one level
above the item there is either a higher root node or the old last top.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it a : Item} {cs : List Item} {r : Ref} {x : Cell}

private theorem excludes_root_slot (hp : ctx.block ≠ 0)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs)
    (hn : a.clean = none) (hb : a.cutBottom = false)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true)
    (hin : inRegion (d+1) a.source (official x.row) = true) : False := by
  unfold childItemsO at hc
  simp only [mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,
    pure,Except.pure,show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl] at hc
  generalize heps : (if d+2 = 2 then (1 : Int) else 0) = eps at hc
  have hε : 0 ≤ eps := by split at heps <;> omega
  split at hc
  · cases Except.ok.inj hc; cases ha
  split at hc
  · split at hc
    · cases Except.ok.inj hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      split_ifs at hn hb hin <;> try contradiction
      all_goals
        simp only [RowLaw.inRegion_slot_iff,decide_eq_false_iff_not,hp,ne_eq,not_false_eq_true,
          true_and] at hin hb
        omega
    · cases Except.ok.inj hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      split_ifs at hn hb hin; try contradiction
      simp only [RowLaw.inRegion_slot_iff,decide_eq_false_iff_not] at hin hb
      omega
  · rename_i C hC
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
      split_ifs at hn hin; try contradiction
      exact absurd (RowLaw.inRegion_slot_iff.mp hin).2 (by omega)

theorem MarkerContext.root_member (h : MarkerContext p ctx)
    (hm : (r,x) ∈ realNodes ctx.source ctx.rootColumn)
    (hl : official x.row < official p.lastTop.row) :
    x.row ∈ p.boundaries := by
  rw [h.source,h.run.rootc] at hm
  obtain ⟨a,i,ha,hi,_⟩ := mem_realNodes_iff.mp hm
  have hir : i+1 ≤ p.root.index := by
    by_contra! ht
    have ha' := (WyPto.Mountain.initial_eq_reduced_of_lt p h.last p.root_before_last).symm.trans ha
    have hhigh := WyPto.Mountain.root_column_high_row p h.last ht (c := x) ⟨a,ha',hi⟩
    exact (not_lt_of_ge hhigh) (row_lt_of_official (p.top_row_gt_one h.last).le hl)
  exact p.root_prefix_mem_boundaries ha hi hir
    (ne_of_gt (Row.zero_lt_one.trans_le (realNodes_row_one_le p.initial_valid hm)))

theorem CopySite.next_boundary (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hn : it.clean = none) (hb : it.cutBottom = false)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    ∃ B ∈ p.boundaries, x.row < B ∧ Row.jump x.row B ≤ d+2 := by
  obtain ⟨hm,hin,_⟩ := RowLaw.topIn_spec hr
  have hV := build_valid_of_success h.run.top.build
  have h1 : 1 ≤ x.row := realNodes_row_one_le hV hm
  cases hit with
  | base hp =>
    obtain ⟨k,j,_,hj,he⟩ := RowLaw.mem_lowerItems hp
    simp only [Prod.mk.injEq,Nat.succ.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨p.lastTop.row,List.mem_cons_self, row_lt_of_official (p.top_row_gt_one h.last).le
      (reach_lt (ctx := ctx) (.base hp) _ hin),?_⟩
    rw [← Classification.stored_official h1,
      ← Classification.stored_official (p.top_row_gt_one h.last).le, JumpLaw.jump_stored,
      Row.jump_le_iff]
    exact RowLaw.inRegion_iff'.mp (RowLaw.inRegion_slot_iff.mp hin).1
  | @child _ u a cs hit hc ha =>
    obtain ⟨j,hj⟩ := childItemsO_sources hc it ha
    have hsub := hin
    rw [hj,RowLaw.inRegion_slot_iff] at hsub
    obtain ⟨⟨s,y⟩,ht⟩ := filter_last_exists
      (P := fun z => inRegion (d+3) u.source (official z.2.row)) hm hsub.1
    have ht' : topIn ctx.source ctx.rootColumn (d+3) u.source = some (s,y) := ht
    obtain ⟨hy,hyin,hmax⟩ := RowLaw.topIn_spec ht'
    have hle := hmax _ hm hsub.1
    have hlt : x.row < y.row := by
      by_contra! hge
      have he : (r,x) = (s,y) := realNodes_index_eq hm hy (le_antisymm hle (by
        by_contra! hidx
        obtain ⟨b,i,hb',hi,hei⟩ := mem_realNodes_iff.mp hm
        obtain ⟨b',k,hb'',hk,hek⟩ := mem_realNodes_iff.mp hy
        cases Option.some.inj (hb'.symm.trans hb'')
        rw [hei,hek] at hidx
        exact not_lt.mpr hge ((WyPto.Mountain.ColumnCopyData.column_valid_of hV hb').rows_strict
          _ _ _ _ hi hk hidx)))
      cases he
      exact excludes_root_slot h.positive hc ha hn hb ht' hv hin
    refine ⟨y.row,h.root_member hy (reach_lt hit _ hyin),hlt,?_⟩
    rw [← Classification.stored_official h1,
      ← Classification.stored_official (show 1 ≤ y.row from h1.trans hlt.le),JumpLaw.jump_stored,
      Row.jump_le_iff]
    intro k hk
    exact (RowLaw.inRegion_iff'.mp hsub.1 k hk).trans (RowLaw.inRegion_iff'.mp hyin k hk).symm

theorem root_min_power (p : Preparation f l) (hl : 1 < l)
    {C : Row} (hC : C ∈ p.boundaries) (ht : C < p.lastTop.row) :
    ∃ k, Row.bump C k ∈ p.boundaries ∧
      ∀ b ∈ p.boundaries, C < b → Row.bump C k ≤ b := by
  obtain ⟨a,ha,_⟩ := cellAt_ok_iff.mp p.initial_root
  rcases p.boundary_member_cases ha hC with he | ⟨i,x,hi,hx,rfl⟩
  · exact absurd he ht.ne
  obtain ⟨u,_,v,k,he,rfl,hkt,_,hh⟩ := p.root_boundary_partition hl ha hx hi
  refine ⟨k,by rw [he]; simp,?_⟩
  intro b hb hlt
  rcases p.boundary_member_cases ha hb with rfl | ⟨j,y,hj,hy,rfl⟩
  · exact hkt
  apply hh j y _ hj hy
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hij
  · exact absurd (congrArg Cell.row (Option.some.inj (hx.symm.trans hy))) hlt.ne
  exact absurd ((WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid ha).rows_strict
    _ _ _ _ hy hx hij) (not_lt.mpr hlt.le)

theorem MarkerContext.no_inner_boundary (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x)) :
    ∀ b ∈ p.boundaries, x.row < b → Row.bump x.row (d+1) ≤ b := by
  intro b hb hlt
  by_contra! hgt
  obtain ⟨hm,hin,hmax⟩ := RowLaw.topIn_spec hr
  have hV := build_valid_of_success h.run.top.build
  have h1 : 1 ≤ x.row := realNodes_row_one_le hV hm
  have hj := Row.jump_le_of_lt_bump hlt.le hgt
  rw [← Classification.stored_official h1,← Classification.stored_official (h1.trans hlt.le),
    JumpLaw.jump_stored] at hj
  have hbi : inRegion (d+2) it.source (official b) = true := by
    rw [RowLaw.inRegion_iff']
    intro k hk
    rw [← Row.jump_le_iff.mp hj k hk]
    exact RowLaw.inRegion_iff'.mp hin k hk
  obtain ⟨a,ha,_⟩ := cellAt_ok_iff.mp p.initial_root
  rcases p.boundary_member_cases ha hb with rfl | ⟨i,y,hi,hy,rfl⟩
  · exact lt_irrefl _ (reach_lt hit _ hbi)
  cases i with
  | zero =>
    cases Option.some.inj (hy.symm.trans
      (WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid ha).phantom)
    exact not_lt.mpr (Row.zero_le _) hlt
  | succ i =>
    have hh : (⟨p.root.column,i+1⟩,y) ∈ realNodes ctx.source ctx.rootColumn := by
      rw [h.source,h.run.rootc]
      exact mem_realNodes_iff.mpr ⟨a,i,ha,hy,rfl⟩
    exact not_lt.mpr (realNodes_row_le hV hh hm (hmax _ hh hbi)) hlt

theorem CopySite.fresh_cap (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hn : it.clean = none) (hb : it.cutBottom = false)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    Row.bump x.row (d+1) ∈ p.boundaries := by
  obtain ⟨hm,hin,_⟩ := RowLaw.topIn_spec hr
  have hl := reach_lt hit _ hin
  obtain ⟨k,hk,hmin⟩ := root_min_power p h.last (h.root_member hm hl)
    (row_lt_of_official (p.top_row_gt_one h.last).le hl)
  have hlo := h.no_inner_boundary hit hr _ hk (Row.lt_bump _ _)
  obtain ⟨B,hB,hlt,hj⟩ := h.next_boundary hit hn hb hr hv
  have hhi := lt_of_le_of_lt (hmin B hB hlt) (Row.lt_cap_of_jump_le hj)
  have he : k = d+1 := by
    rcases lt_trichotomy k (d+1) with hlt | he | hgt
    · exact absurd (Row.bump_strictMono_exponent x.row hlt) (not_lt_of_ge hlo)
    · exact he
    exact absurd hhi (not_lt.mpr ((Row.bump_strictMono_exponent x.row).monotone hgt))
  rwa [← he]

end WyPto.Cmp

#print axioms WyPto.Cmp.CopySite.fresh_cap
