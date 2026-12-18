import WyPto.Transfer.Literal

/-! A common upper row at the root and at a later boundary. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

theorem previous (hv : MountainValid A) (hi : i < (col A p).size)
    (he : below A p (row A p i) = .ok r) : r = ⟨p,i-1⟩ := by
  have hc := col_read (read_column (read_exists hi).choose_spec)
  obtain ⟨h,x,hx,lt⟩ := below_result hc he
  have hlt : r.index < i := (row_lt_iff hv (read_lt (A:=A) (p:=p) hx) hi).mp
    ((row_read hc hx).trans_lt lt)
  obtain ⟨y,hy⟩ := read_exists (show i-1 < (col A p).size by omega)
  have hle := below_max_index hc he hy ((row_of_read hy).symm.trans_lt (row_strict hv (by omega) hi))
  exact congrArg₂ Ref.mk h (by omega)

theorem first_rows (h : MountainValid A) (hp : p < A.size) :
    row A p 0 = 0 ∧ row A p 1 = 1 := by
  have hc := col_valid h hp
  obtain ⟨x,hx⟩ := read_exists (show 1 < (col A p).size from hc.size_ge_two)
  exact ⟨row_of_read (x:=phantom) (A:=A) (p:=p) hc.phantom,
    (row_of_read hx).trans (hc.bottom_row _ hx)⟩

theorem high_related (t : Preparation f l) (hl : 1 < l) (n : Nat)
    (hi : i < (col t.reduced t.root.column).size) (gt : t.root.index < i)
    (li : 1 < i) :
    let A := t.physicalBlock hl n
    let q := A.size-1
    j < (col A q).size → row A q j = row t.reduced t.root.column i →
      Related A t.root.column i q j := by
  intro A q hj he
  have hv := (t.physicalBlock_ready hl n).valid
  have hb := root_base t hl n
  have hr := root_lt t
  have hi' : i < (col A t.root.column).size := by rw [hb]; exact hi
  have hp := read_column (read_exists hi').choose_spec
  have hq := read_column (read_exists hj).choose_spec
  have he' : row A t.root.column i = row A q j := by
    rw [he]; simp only [row,hb,A]
  have lj : 1 < j := by
    have lt := row_strict hv li hi'
    rw [(first_rows hv hp).2,he',← (first_rows hv hq).2] at lt
    exact (row_lt_iff hv (col_valid hv hq).size_ge_two hj).mp lt
  obtain ⟨x,hx⟩ := read_exists hi
  have hm := (high_mem (t:=t) (A:=t.reduced) (p:=t.root.column)
      (T:=x.row) (k:=parentNumber id (RL x))).mpr
    ⟨((root_high hl hi).mp gt).trans_eq (row_of_read hx),i,x,hx,rfl,rfl⟩
  rw [← high_boundary t hl n] at hm
  obtain ⟨_,k,y,hy,eq,code⟩ := high_mem.mp hm
  have hkj := row_inj hv (read_lt hy) hj
    (((row_of_read hy).trans eq).trans (he.trans (row_of_read hx)).symm)
  subst k
  have hx' : read A t.root.column i = some x := by rw [read,hb]; exact hx
  obtain ⟨b,h⟩ := physical_build t hl n
  have hleft {u d : Nat} {z : Cell} (h0 : 1 < d) (hr : read A u d = some z) :
      ∃ r, z.left = some r := by
    obtain ⟨r,_,hr',_⟩ := build_above_bottom_stored_parent h (cell_of_read hr) h0
    exact ⟨_,hr'⟩
  obtain ⟨r,rl⟩ := hleft li hx'
  obtain ⟨s,sl⟩ := hleft lj hy
  simp only [parentNumber,RL,sl,rl,id,Nat.add_right_cancel_iff] at code
  have e : r = s := by
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact same_left h hx' hy rl sl code.symm eq.symm
  exact .inr (.inr ⟨by omega,by omega,.inr ⟨_,_,_,hx',hy,rl,sl.trans (congrArg some e.symm)⟩⟩)

theorem boundary_related (t : Preparation f l) (hl : 1 < l) (n : Nat)
    (hi : i < (col t.reduced t.root.column).size) :
    let A := t.physicalBlock hl n
    let q := A.size-1
    j < (col A q).size → row A q j = row t.reduced t.root.column i →
      Related A t.root.column i q j := by
  intro A q hj he
  have hv := (t.physicalBlock_ready hl n).valid
  have hq := read_column (read_exists hj).choose_spec
  have hb := first_rows t.reduced_valid (root_lt t)
  have ha := first_rows hv hq
  have hs := (col_valid hv hq).size_ge_two
  by_cases hi0 : i = 0
  · rw [hi0,hb.1,← ha.1] at he
    exact .inl ⟨hi0,row_inj hv hj (by omega) he⟩
  by_cases hi1 : i = 1
  · rw [hi1,hb.2,← ha.2] at he
    exact .inr (.inl ⟨hi1,row_inj hv hj hs he⟩)
  rcases lt_or_ge t.root.index i with gt|le
  · exact high_related t hl n hi gt (by omega) hj he
  have hl0 : 0 < j := by
    by_contra! hn
    have h := row_strict t.reduced_valid (show 0 < i by omega) hi
    rw [← he,hb.1,show j = 0 by omega,ha.1] at h
    exact lt_irrefl _ h
  refine .inr (.inr ⟨by omega,hl0,.inl ?_⟩)
  simp only [row,root_cols t hl] at he
  rw [root_cols t hl] at hi
  have hp := read_column (read_exists hi).choose_spec
  have hU := node_upper hp (i:=i-1) (by rw [Nat.sub_add_cancel (by omega)]; exact hi)
  obtain ⟨r,x,hr,_,path⟩ := t.blocks_low_boundary_path_of_run hl (t.physicalBlock_run hl n)
    (by change 0 < i-1; omega) rfl (by change i-1 < t.root.index; omega) hU
  rw [node_height,Nat.sub_add_cancel (show 1 ≤ i by omega)] at hr
  change row A q j = row t.initial t.root.column i at he
  rw [← he] at hr
  rw [previous hv hj hr] at path
  exact path

end
end WyPto.Chain.Subdivision
