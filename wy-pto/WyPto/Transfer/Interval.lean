import WyPto.Transfer.Active
import WyPto.Transfer.Rungs

/-! A single interval between consecutive physical images. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

namespace Stage
variable (b : Stage t hl n)
local notation "F" => Frame.ofMountain t.reduced

theorem output_col (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) (o : b.Occ (node _ _ _ hp hi)) :
    col b.out (b.action.dest p) = o.column := by
  apply col_eq
  rw [← (show o.outputRef.column = b.action.dest p from congrArg Ref.column (b.occ_ref hp hi h o))]
  exact o.preserved.column_read (show (o.before.push o.column)[o.before.size]? = some o.column by simp)

theorem filled (hp : p < t.reduced.size) (h : t.root.column < p)
    (hx : read t.reduced p i = some x) (hy : read t.reduced p (i+1) = some y)
    (he : y.left = some s) (hm : BucketMem t.marked p ⟨p,i⟩) :
    slice (edges (col b.out (b.action.dest p))) (b.action.pos p i) (b.action.last p i) =
      chain (steps b.out (b.action.dest s.column))
        (b.action.pos s.column s.index) (b.action.last s.column s.index) := by
  have hi := read_lt hx
  let o := b.occ (node _ _ _ hp hi) h
  let md := o.data.marker_data ⟨p,i⟩ hm
  have ha : t.reduced[p]? = some o.data.sources :=
    (o.state.base_ambient _ hp).symm.trans o.data.source_column
  have hc : x = md.current := by
    rw [read,col_eq ha] at hx
    exact Option.some.inj (hx.symm.trans md.current_at)
  have hu : y = md.upper := by
    rw [read,col_eq ha] at hy
    exact Option.some.inj (hy.symm.trans md.upper_at)
  have hs : s = md.sourceParent :=
    Option.some.inj (he.symm.trans (hu.symm ▸ md.upper_left))
  have hg := (mark_iff h hx hy he).mp hm
  obtain ⟨lt,z,hz,_⟩ := (col_valid t.reduced_valid hp).stored_valid _ _ _ hy he
  have hj := read_lt (read_of_cell hz)
  have hq := b.shape s.column (lt.trans hp)
  have hr := b.active (lt.trans hp) hj hg.2
  have hh := (raw_law t.reduced_build (raw_of_left t.reduced_build hy he)).2.1
  change row t.reduced p (i+1) = Row.B (row t.reduced p i) _ at hh
  have hy' := hg.1
  rw [← row_of_read hy,hh,Row.B,degree_bump,Row.jump_eq_zero] at hy'
  have hs' : b.action.image b.out s.column s.index = md.current.row :=
    hr.1.trans (hy'.symm.trans ((row_of_read hx).trans (congrArg Cell.row hc)))
  have ht : b.action.endpoint b.out s = md.targetCell.row := by
    have hq' := hr.2
    rw [b.state.referenceAt_preserved,← hy',row_of_read hx,hc,← o.state.referenceAt_preserved] at hq'
    exact Except.ok.inj (hq'.symm.trans md.reference)
  have hm' : md.parentNodes = col b.out (b.action.dest s.column) ∧
      md.sourceParent.column+(n+1)*(t.reduced.size-1-t.root.column) = b.action.dest s.column := by
    have ha' : t.root.column ≤ s.column := hg.2.le
    have e : md.sourceParent.column+(n+1)*(t.reduced.size-1-t.root.column) = b.action.dest s.column := by
      rw [← hs,b.dest ha',t.reduced_block_width]
    have hmem := md.parent_nodes
    have hlt := (Array.getElem?_eq_some_iff.mp hmem).1
    refine ⟨?_,e⟩
    rw [← e]
    exact (col_eq (o.preserved.column_read
      (show (o.before.push o.column)[_]? = some md.parentNodes by
        rw [Array.getElem?_push,if_neg (ne_of_lt hlt)]; exact hmem))).symm
  have hv := col_valid (t.physicalBlock_ready hl (n+1)).valid (b.dest_lt hp)
  obtain ⟨c,hrc⟩ := read_exists ((b.shape p hp).bound hi)
  have hec : c.row = md.current.row := (row_of_read hrc).symm.trans
    (((b.starts hp hi h).2.1 hm).trans ((row_of_read hx).trans (congrArg Cell.row hc)))
  have heo : o.read.outputCell.row = md.targetCell.row := by
    have href := o.read.marked_reference hm
    have h0 := o.read.source_at
    rw [congrArg Cell.row (Option.some.inj (h0.symm.trans md.current_at))] at href
    exact Except.ok.inj (href.symm.trans md.reference)
  have hro := b.end_read hp hi h o
  rw [read,b.output_col hp hi h o] at hrc hro
  rw [b.output_col hp hi h o] at hv ⊢
  have e := marker_slice o.data o.read.copy_run hv hm hrc hro hec heo
  obtain ⟨v,hv'⟩ := physical_build t hl (n+1)
  rw [e,← fill_steps hv' (hq.last_ge hj) (hq.last_lt hj)]
  change (fillCellsAscending md.parentNodes _ md.current.row md.targetCell.row).map tag =
    (fillCellsAscending _ _ (b.action.image b.out s.column s.index) (b.action.endpoint b.out s)).map tag
  rw [hm'.1,hm'.2,ht,hs']

theorem piece (hp : p < t.reduced.size) (h : t.root.column < p)
    (hy : read t.reduced p (i+1) = some y) :
    slice (edges (col b.out (b.action.dest p))) (b.action.pos p i) (b.action.pos p (i+1)) =
      b.action.send b.out (tag y) := by
  have hi := Nat.lt_of_succ_lt (read_lt hy)
  obtain ⟨x,hx⟩ := read_exists hi
  have cv := col_valid t.reduced_valid hp
  obtain ⟨s,he⟩ := cv.stored_exists _ _ hy (by omega) (by omega)
  obtain ⟨z,hz,hl',ed⟩ := b.step hp h hy he
  have shape := b.shape p hp
  have hg := shape.last_ge hi
  have eq := shape.last_succ hi
  let ys := edges (col b.out (b.action.dest p))
  have heq : slice ys (b.action.pos p i) (b.action.pos p (i+1)) =
      slice ys (b.action.pos p i) (b.action.last p i) ++ [tag z] := by
    rw [← eq] at hz ⊢
    obtain ⟨hi',he'⟩ := List.getElem?_eq_some_iff.mp (tag_at hz)
    have len : b.action.pos p i ≤ (ys.take (b.action.last p i)).length := by
      rw [List.length_take,min_eq_left hi'.le]; exact hg
    rw [slice,slice,List.take_succ_eq_append_getElem hi',he',List.drop_append_of_le_length len]
  rw [heq]
  simp only [Map.send,tag,he,hl',Option.getD_some,ed,address]
  congr 1
  by_cases hm : BucketMem t.marked p ⟨p,i⟩
  · rw [if_pos (mark_iff h hx hy he |>.mp hm).1]
    exact b.filled hp h hx hy he hm
  have hn := (b.starts hp hi h).2.2 hm
  rw [hn,slice,List.drop_take_self]
  split
  · rename_i h0
    have inactive := mt (mark_iff h hx hy he).mpr hm
    obtain ⟨lt,_,hz,_⟩ := cv.stored_valid _ _ _ hy he
    rw [b.inactive (lt.trans hp) (read_lt (read_of_cell hz)) (fun ha => inactive ⟨h0,ha⟩),
      chain_self]
  · rfl

theorem copy (hp : p < t.reduced.size) (h : t.root.column < p) :
    b.action.Copy t.reduced b.out p := by
  let xs := edges (col t.reduced p)
  let ys := edges (col b.out (b.action.dest p))
  have g := b.shape p hp
  have ht (i : Nat) (hi : i < (col t.reduced p).size) :
      ys.take (b.action.pos p i) = (xs.take i).flatMap (b.action.send b.out) := by
    induction i with
    | zero => simp [b.zero]
    | succ i ih =>
      obtain ⟨y,hy⟩ := read_exists hi
      obtain ⟨hi',he'⟩ := List.getElem?_eq_some_iff.mp (tag_at hy)
      have eq := ih (Nat.lt_of_succ_lt hi)
      rw [List.take_succ_eq_append_getElem hi',he',List.flatMap_append,← eq,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,← b.piece hp h hy]
      have a := g.strict i (Nat.lt_of_succ_lt hi)
      have e := List.take_append_drop (b.action.pos p i) (ys.take (b.action.pos p (i+1)))
      rw [List.take_take,min_eq_left a.le] at e
      exact e.symm
  have hc := (col_valid t.reduced_valid hp).size_ge_two
  have lx : xs.length = (col t.reduced p).size-1 := by simp [xs,edges]
  have ly : ys.length = (col b.out (b.action.dest p)).size-1 := by simp [ys,edges]
  have last : b.action.pos p xs.length = ys.length := by
    have h1 := g.strict xs.length (by omega)
    rw [show xs.length+1 = (col t.reduced p).size by omega,g.end_eq] at h1
    have hn : ¬ BucketMem t.marked p ⟨p,xs.length⟩ := by
      intro hm
      let o := b.occ (node _ p xs.length hp (by omega)) h
      have hu := (Array.getElem?_eq_some_iff.mp (o.data.marker_data _ hm).upper_at).1
      have ha : t.reduced[p]? = some o.data.sources :=
        (o.state.base_ambient _ hp).symm.trans o.data.source_column
      rw [col_eq ha] at lx
      change xs.length+1 < _ at hu
      omega
    have hi := (b.starts hp (i:=xs.length) (by omega) h).2.2 hn
    rw [Map.last,show xs.length+1 = (col t.reduced p).size by omega,g.end_eq] at hi
    exact hi.symm.trans ly.symm
  refine ⟨g,?_,fun i hi => ?_⟩
  · have e := ht xs.length (by omega)
    rw [last,List.take_length,List.take_length] at e
    exact e
  · have h' := congrArg List.length (ht i hi)
    rw [List.length_take,min_eq_left (by have := g.bound hi; omega)] at h'
    exact h'

end Stage
end
end WyPto.Chain.Subdivision
