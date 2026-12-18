import WyPto.Transfer.BlockHeight

/-!
# Reading the old last source below its deleted top
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Chain
open WyPto.Mountain (RowIn rowIn_iff mem_rows_iff)

variable {f : List Nat} {l d i : Nat} {p : Preparation f l} {ctx : Context}
  {a b : Column} {C : Row} {it : Item} {x : Cell} {r : Ref}

theorem low_source (hl : 1 < l)
    (ha : p.initial[i]? = some a) (hb : p.reduced[i]? = some b)
    (hi : i ≤ f.length) {q : Option Ref} (hC : C < p.lastTop.row) :
    (C,q) ∈ b.toList.map RL ↔ (C,q) ∈ a.toList.map RL := by
  rcases hi.eq_or_lt with rfl | h
  · obtain ⟨c,hc,_⟩ := cellAt_ok_iff.mp p.initial_root
    have hcr := (WyPto.Mountain.initial_eq_reduced_of_lt p hl p.root_before_last).symm.trans hc
    have hh : (C,q) ∉ (c.toList.drop (p.root.index+1)).map RL := by
      intro hm
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_drop, Array.getElem_toList] at he
      have hev := congrArg Prod.fst he
      have hhigh := WyPto.Mountain.root_column_high_row p hl
        (by omega : p.root.index < p.root.index+1+j) (c := c[p.root.index+1+j]'(by
          simp only [List.length_drop,Array.length_toList] at hj; omega))
        ⟨c,hcr,Array.getElem?_eq_getElem _⟩
      exact not_lt.mpr (hhigh.trans_eq hev) hC
    rw [reduced_list hl ha hb hc,List.map_append,List.mem_append,or_iff_left hh]
    conv => rhs; rw [last_split ha,List.map_append,List.mem_append]
    have hne : (C,q) ≠ RL p.lastTop := fun h => hC.ne (congrArg Prod.fst h)
    simp only [List.map_cons,List.map_nil,List.mem_singleton,hne,or_false,decrementPrefix,List.map_map]
    rfl
  · rw [WyPto.Mountain.initial_eq_reduced_of_lt p hl h] at ha
    cases Option.some.inj (ha.symm.trans hb)
    rfl

theorem low_rows (hl : 1 < l) (hi : i ≤ f.length) (hC : C < p.lastTop.row) :
    RowIn p.reduced i C ↔ RowIn p.initial i C := by
  have h1 : i < p.initial.size := by simp [build_size p.initial_build]; omega
  have h2 : i < p.reduced.size := by rw [p.reduced_size_eq]; omega
  have ha := Array.getElem?_eq_getElem h1
  have hb := Array.getElem?_eq_getElem h2
  have iff' (a : Column) : C ∈ a.toList.map Cell.row ↔ ∃ q, (C,q) ∈ a.toList.map RL := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨x.left,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
    · rintro ⟨q,hq⟩
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨x,hx,congrArg Prod.fst he⟩
  rw [rowIn_iff ha,rowIn_iff hb,← mem_rows_iff,← mem_rows_iff,iff',iff']
  exact exists_congr fun _ => low_source hl ha hb hi hC

theorem MarkerContext.last_top (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hc : Row.bump x.row (d+1) ≤ p.lastTop.row) :
    ∃ U, CapTop p.reduced f.length (Row.bump x.row (d+1)) U ∧ x.row < U ∧
      heightOf (d+2) (topIn ctx.source ctx.lastColumn (d+2) it.source) =
        (official U).coeff d := by
  obtain ⟨hm,hi,_⟩ := RowLaw.topIn_spec hr
  have h1 : 1 ≤ x.row := realNodes_row_one_le (build_valid_of_success h.run.top.build) hm
  have hpos := Row.zero_lt_one.trans_le h1
  obtain ⟨m,y,hmy,hy,he⟩ := last_marker h.last (h.root_member hm (reach_lt hit _ hi)) hpos hc
  have hrow := WyPto.Mountain.rowIn_of_rootRows p h.last (p.reduced_root_rows h.last) hmy hy
  rw [he,p.reduced_size_eq,Nat.add_sub_cancel] at hrow
  have ho := (low_rows h.last le_rfl ((Row.lt_bump _ _).trans_le hc)).mp hrow
  have hlast : ctx.lastColumn = f.length := by
    rw [h.run.last,h.source,build_size p.initial_build]; simp
  rw [hlast,h.source]
  obtain ⟨u,hu,he'⟩ := real_of_rowIn p.initial_valid hpos ho
  obtain ⟨v,hv⟩ := filter_last_exists
    (P := fun z => inRegion (d+2) it.source (official z.2.row)) hu (by rw [he']; exact hi)
  have hv' : topIn p.initial f.length (d+2) it.source = some v := hv
  obtain ⟨hle,hcap⟩ := cap_top_of_topIn p.initial_valid h1 hi ho hv'
  rw [hv']
  refine ⟨_,⟨(low_rows h.last le_rfl (hcap.below.trans_le hc)).mpr hcap.mem,
    hcap.below,fun z hz hlt => hcap.max z ((low_rows h.last le_rfl (hlt.trans_le hc)).mp hz) hlt⟩,?_,rfl⟩
  obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h.run.top.top
  rw [h.run.rootc] at hr
  have hmd := Classification.Proofs.CopyShape.md_source _ _ h.run.top.build a _ ha ht _
    h.run.top.left h.run.top.real d it.source (reach_lt hit) r x hr
  rw [← h.run.last,hlast,h.source,hv'] at hmd
  exact hle.lt_of_ne (fun eq => by
    change (official x.row).coeff d < (official v.2.row).coeff d at hmd
    rw [eq] at hmd
    exact lt_irrefl _ hmd)

end WyPto.Cmp

#print axioms WyPto.Cmp.MarkerContext.last_top
