import WyPto.Transfer.Ends

/-! The final rung of each copied source edge. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

namespace Stage
variable (b : Stage t hl n)
local notation "F" => Frame.ofMountain t.reduced

def address (s : Ref) : Ref :=
  ⟨b.action.dest s.column,b.action.last s.column s.index⟩

theorem raw (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) (o : b.Occ (node _ _ _ hp hi))
    (hs : s.column < t.reduced.size) (hj : s.index < (col t.reduced s.column).size)
    (he : (F).P (node _ _ _ hp hi) = some (node _ _ _ hs hj)) :
    RawRefEdge b.out o.outputRef (b.address s) := by
  rcases lt_trichotomy s.column t.root.column with lt|eq|gt
  · have e : b.address s = s := by
      simp [address,action,Map.last,shiftParent,lt,not_le_of_gt lt]
    rw [e]
    exact (b.state.recorded_fixed_parent b.history hl he h hp lt o).1
  · cases s with
    | mk c j =>
      change c = _ at eq
      subst c
      obtain ⟨a,ha⟩ := b.state.recorded_root_parent_exists b.history hl
        (t.physicalBlock_run hl n) he rfl hp o
      rw [b.root_endpoint hj a] at ha
      exact ha
  · let u := b.occ (node _ _ _ hs hj) gt
    have g := b.state.recorded_effective_parent b.history hl he gt hp o u
    rw [b.occ_ref hs hj gt u] at g
    exact g

theorem retained (hp : p < t.reduced.size) (h : t.root.column < p) (pos : 0 < i)
    (hy : read t.reduced p (i+1) = some y) (he : y.left = some s) :
    ∃ z, read b.out (b.action.dest p) (b.action.pos p (i+1)) = some z ∧
      z.left = some (b.address s) ∧ degree z.row = degree y.row := by
  have hv := t.reduced_valid
  have hN := build_normal_of_success t.reduced_build
  have hi := Nat.lt_of_succ_lt (read_lt hy)
  have edge := raw_of_left t.reduced_build hy he
  obtain ⟨_,z,hz,_⟩ := (col_valid hv hp).stored_valid _ _ _ hy he
  have hr := read_of_cell hz
  have hs := read_column hr
  have hj := read_lt hr
  let u := node _ _ _ hp hi
  let a := node _ _ _ hs hj
  have hreal : Frame.Real u := pos
  have e : (F).P u = some a :=
    (hN.rawParent_eq_P hreal).symm.trans (edge.rawParent rfl rfl)
  let o := b.occ u h
  have g := b.raw hp hi h o hs hj e
  obtain ⟨v,bv⟩ := physical_build t hl (n+1)
  obtain ⟨x,d,m,hx,hd,hl',hm⟩ := id g
  obtain ⟨a',ha',hc⟩ := Canonical.frame_node_of_cellAt hm
  have jmp := o.raw_parent_jump hl (build_normal_of_success bv).rawRowGeometry e
    (g.rawParent o.keyNode_ref ha')
  have hx' : x = o.read.outputCell := Except.ok.inj (hx.symm.trans o.output_read)
  rw [o.keyNode_height,show (Frame.ofMountain b.out).height a' = m.row from congrArg Cell.row hc,
    node_height,node_height,← hx'] at jmp
  have htarget := (raw_law bv g).2.1
  have hd' : read b.out o.outputRef.column (o.outputRef.index+1) = some d := read_of_cell hd
  rw [row_of_read hd',row_of_read (read_of_cell hx),row_of_read (read_of_cell hm)] at htarget
  have hsource : row t.reduced p (i+1) = Row.B (row t.reduced p i)
      (row t.reduced s.column s.index) := (raw_law t.reduced_build edge).2.1
  refine ⟨d,?_,hl',?_⟩
  · rw [b.pos_occ hp hi h o,← (show o.outputRef.column = b.action.dest p from
        congrArg Ref.column (b.occ_ref hp hi h o))]
    exact hd'
  · rw [← row_of_read hy,hsource,htarget,Row.B,Row.B,degree_bump,degree_bump]
    exact jmp

theorem one (hp : p < t.reduced.size) : b.action.pos p 1 = 1 := by
  rcases lt_trichotomy p t.root.column with lt|eq|gt
  · simp [action,lt]
  · subst p
    rw [b.root_pos]
    obtain ⟨lt,e⟩ := Border.spec hl n (i:=1) (col_valid t.reduced_valid (root_lt t)).size_ge_two
    have hv := b.state.start_valid
    have hs := read_column (read_exists lt).choose_spec
    exact row_inj hv lt (col_valid hv hs).size_ge_two
      ((e.trans (first_rows t.reduced_valid (root_lt t)).2).trans (first_rows hv hs).2.symm)
  exact b.bottom hp gt

theorem step (hp : p < t.reduced.size) (h : t.root.column < p)
    (hy : read t.reduced p (i+1) = some y) (he : y.left = some s) :
    ∃ z, read b.out (b.action.dest p) (b.action.pos p (i+1)) = some z ∧
      z.left = some (b.address s) ∧ degree z.row = degree y.row := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · have aux {v : List Nat} {A : Mountain} {p : Nat} (b : build v = .ok A) (hp : p < A.size) (h : 0 < p) :
        ∃ z, read A p 1 = some z ∧ z.left = some ⟨p-1,0⟩ ∧ z.row = 1 := by
      obtain ⟨z,hz,hl⟩ := build_bottom_legs b p hp
      have hr : read A p 1 = some z := by simpa [read,col,Array.getElem?_eq_getElem hp] using hz
      exact ⟨z,hr,by rwa [if_neg h.ne'] at hl,(col_valid (build_valid_of_success b) hp).bottom_row _ hr⟩
    obtain ⟨v,hv⟩ := physical_build t hl (n+1)
    obtain ⟨m,hm,e,hr⟩ := aux (v:=f++[l-1]) t.reduced_build hp (by omega)
    cases Option.some.inj (hm.symm.trans hy)
    cases Option.some.inj (he.symm.trans e)
    obtain ⟨z,hz,el,er⟩ := aux (v:=v) hv (b.dest_lt hp) (by rw [b.dest h.le]; omega)
    rw [b.one hp]
    refine ⟨z,hz,?_,by rw [hr,er]⟩
    change z.left = some ⟨b.action.dest (p-1),b.action.last (p-1) 0⟩
    rw [el,b.dest h.le,b.dest (show t.root.column ≤ p-1 by omega),Map.last,
      b.one (show p-1 < t.reduced.size by omega),show p+b.shift-1 = p-1+b.shift by omega]
  exact b.retained hp h pos hy he

theorem shape (p : Nat) (hp : p < t.reduced.size) : b.action.Shape t.reduced b.out p := by
  rcases lt_trichotomy p t.root.column with lt|eq|h
  · have hc : col b.out p = col t.reduced p := by simp only [col,b.state.base_ambient _ hp]
    constructor
    · exact b.zero _
    · simp [action,shiftParent,lt,not_le_of_gt lt,hc]
    · intro i _; simp [action,lt]
    · intro i _; simp [action,shiftParent,lt,not_le_of_gt lt,row,hc]
  · exact eq.symm ▸ b.root_shape
  have cv := col_valid t.reduced_valid hp
  have hv := (t.physicalBlock_ready hl (n+1)).valid
  refine ⟨b.zero _,?_,?_,?_⟩
  · let i := (col t.reduced p).size-1
    have e : i+1 = (col t.reduced p).size := Nat.sub_add_cancel (by have := cv.size_ge_two; omega)
    have hi : i < (col t.reduced p).size := e.le
    let u := node _ _ _ hp hi
    let o := b.occ u h
    have ht : (F).upper u = none := by
      have hn : ¬ i+1 < (F).length ⟨p,hp⟩ := by
        change ¬ i+1 < t.reduced[p].size
        simpa [col,Array.getElem?_eq_getElem hp] using (not_lt_of_ge e.ge)
      simp [u,node,Frame.upper,hn]
    have hc : col b.out (b.action.dest p) = o.column := col_eq (by
      rw [← (show o.outputRef.column = b.action.dest p from
        congrArg Ref.column (b.occ_ref hp hi h o))]
      exact o.preserved.column_read (show (o.before.push o.column)[o.before.size]? = some o.column by simp))
    rw [← e,b.pos_occ hp hi h o,hc]
    change o.read.outputIndex+1 = o.column.size
    rw [o.top_output_index hl ht,Nat.sub_add_cancel (by have := (Array.getElem?_eq_some_iff.mp o.read.output_at).1; omega)]
  · intro i hi
    have a := (b.starts hp hi h).1
    have g := b.pos_occ hp hi h (b.occ _ h)
    unfold Map.last at a
    omega
  · intro i hi
    obtain ⟨y,hy⟩ := read_exists hi
    obtain ⟨s,he⟩ := cv.stored_exists _ _ hy (by omega) (by omega)
    obtain ⟨z,hz,_,hdeg⟩ := b.step hp h hy he
    rw [row_of_read hz,row_of_read hy,hdeg]

end Stage
end
end WyPto.Chain.Subdivision
