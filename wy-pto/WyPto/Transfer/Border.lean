import WyPto.Transfer.BoundaryPath

/-! The subdivision of the root column by the preceding boundary. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}
namespace Border

def slot (t : Preparation f l) (hl : 1 < l) (n i : Nat) :=
  if h : i < Array.size (col t.reduced t.root.column) then (root_has t hl n h).choose
  else Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))

theorem spec (hl : 1 < l) (n : Nat) (hi : i < (Array.size (col t.reduced t.root.column))) :
    slot t hl n i < (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))) ∧ row (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1) (slot t hl n i) = row t.reduced (t.root.column) i := by
  rw [slot,dif_pos hi]
  exact (root_has t hl n hi).choose_spec

@[simp] theorem end_eq (t : Preparation f l) (hl : 1 < l) (n : Nat) :
    slot t hl n (Array.size (col t.reduced t.root.column)) = (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))) := by simp [slot]

theorem zero (t : Preparation f l) (hl : 1 < l) (n : Nat) : slot t hl n 0 = 0 := by
  have cv := col_valid t.reduced_valid (root_lt t)
  obtain ⟨lt,e⟩ := spec hl n (show 0 < (Array.size (col t.reduced t.root.column)) from lt_trans Nat.zero_lt_one cv.size_ge_two)
  have v := (t.physicalBlock_ready hl n).valid
  have hz := read_column (read_exists lt).choose_spec
  exact row_inj v lt (Nat.zero_lt_of_lt (col_valid v hz).size_ge_two)
    ((e.trans (first_rows t.reduced_valid (root_lt t)).1).trans (first_rows v hz).1.symm)

theorem strict (hl : 1 < l) (n : Nat) (hi : i < (Array.size (col t.reduced t.root.column))) : slot t hl n i < slot t hl n (i+1) := by
  obtain ⟨lt,e⟩ := spec hl n hi
  rcases (show i+1 ≤ (Array.size (col t.reduced t.root.column)) from hi).eq_or_lt with eq|lt'
  · rw [eq,end_eq]; exact lt
  obtain ⟨gt,e'⟩ := spec hl n lt'
  exact (row_lt_iff (t.physicalBlock_ready hl n).valid lt gt).mp
    ((e.trans_lt (row_strict t.reduced_valid (Nat.lt_succ_self _) lt')).trans_eq e'.symm)

theorem cut (hl : 1 < l) (n : Nat) (hi : i ≤ (Array.size (col t.reduced t.root.column))) (hj : j < (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1)))) :
    j < slot t hl n i ↔ ∀ a, i ≤ a → a < (Array.size (col t.reduced t.root.column)) → row (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1) j < row t.reduced (t.root.column) a := by
  rcases hi.eq_or_lt with rfl|lt
  · rw [end_eq]; exact iff_of_true hj fun a h h' => False.elim (not_lt_of_ge h h')
  obtain ⟨lt',he⟩ := spec hl n lt
  rw [← row_lt_iff (t.physicalBlock_ready hl n).valid hj lt',he]
  exact ⟨fun h _ e k => h.trans_le ((row_le_iff t.reduced_valid lt k).mpr e),
    fun h => h _ le_rfl lt⟩

theorem high_cut (hl : 1 < l) (n : Nat) (hj : j < (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1)))) :
    j < slot t hl n (t.root.index+1) ↔ row (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1) j < t.lastTop.row := by
  have hr := read_lt (read_of_cell t.restored_root)
  rw [cut hl n (show t.root.index+1 ≤ (Array.size (col t.reduced t.root.column)) from hr) hj]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨a,ha,e⟩ := (high_iff t hl n hn).mp ⟨j,hj,rfl⟩
    exact (h a ((root_high hl ha).mpr (hn.trans_eq e.symm)) ha).ne e.symm
  exact fun h a hl' ha => h.trans_le ((root_high hl ha).mp hl')

theorem high_single (hl : 1 < l) (n : Nat) (hi : i < (Array.size (col t.reduced t.root.column))) (gt : t.root.index < i) :
    slot t hl n (i+1) = slot t hl n i + 1 := by
  obtain ⟨lt,e⟩ := spec hl n hi
  have lb := strict hl n hi
  have ub : slot t hl n (i+1) ≤ (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))) := by
    rcases (show i+1 ≤ (Array.size (col t.reduced t.root.column)) from hi).eq_or_lt with eq|gt'
    · rw [eq,end_eq]
    exact (spec hl n gt').1.le
  by_contra hn
  have hk : slot t hl n i + 1 < (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))) := by omega
  have hlt := row_strict (t.physicalBlock_ready hl n).valid (Nat.lt_succ_self _) hk
  rw [e] at hlt
  have high := ((root_high hl hi).mp gt).trans hlt.le
  obtain ⟨a,ha,he⟩ := (high_iff t hl n high).mp ⟨_,hk,rfl⟩
  have hai := (row_lt_iff t.reduced_valid hi ha).mp (hlt.trans_eq he.symm)
  exact ((cut hl n (show i+1 ≤ (Array.size (col t.reduced t.root.column)) from hi) hk).mp (by omega) _ hai ha).ne he.symm

theorem chosen (hl : 1 < l) (n : Nat) (hi : i < (Array.size (col t.reduced t.root.column))) (le : i ≤ t.root.index)
    {refs : List Ref} (hm : t.boundaries.mapM (below (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1)) = .ok refs) :
    referenceAt (t.physicalBlock hl n) refs (row t.reduced (t.root.column) i) = .ok (row (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1) (slot t hl n (i+1)-1)) := by
  have b := t.physicalBlock_ready hl n
  obtain ⟨x,hx⟩ := read_exists hi
  rw [row_of_read hx]
  rw [read,root_cols t hl] at hx
  have hc := col_read (read_column (A:=t.initial) (p:=(t.root.column)) hx)
  obtain ⟨cap,d,s,y,hc',he,_,hb,hy,hs,hq,_,_,hnext⟩ :=
    RootRowsInColumn.root_interval_with_boundary b.boundary_rows b.valid hl hc hx le hm
  suffices s = ⟨(Array.size (t.physicalBlock hl n)-1),slot t hl n (i+1)-1⟩ by
    rw [this] at hy
    rw [hq]
    exact congrArg Except.ok (row_of_read (read_of_cell hy)).symm
  rcases le.eq_or_lt with rfl|lt
  · have hr : x = t.rootCell := Option.some.inj
      ((show read t.initial (t.root.column) t.root.index = some x from hx).symm.trans (read_of_cell t.initial_root))
    rw [t.boundary_cap_eq_lastTop hc hc' (by rw [he,hr]; exact Row.lt_bump _ _)] at hb
    have hy' := read_of_cell hy
    rw [hs] at hy'
    have hlt := (below_result (col_read (RootRowsInColumn.column_lt b.boundary_rows)) hb).2
    obtain ⟨z,hz,hlt⟩ := hlt
    have l := (high_cut hl n (read_lt (A:=(t.physicalBlock hl n)) (p:=(Array.size (t.physicalBlock hl n)-1)) hz)).mpr ((row_read
      (col_read (RootRowsInColumn.column_lt b.boundary_rows)) hz).trans_lt hlt)
    have lk : slot t hl n (t.root.index+1)-1 < (Array.size (col (t.physicalBlock hl n) (Array.size (t.physicalBlock hl n)-1))) := by
      rcases (show t.root.index+1 ≤ (Array.size (col t.reduced t.root.column)) from hi).eq_or_lt with e|g
      · rw [e,end_eq]; have := read_lt (A:=(t.physicalBlock hl n)) (p:=(Array.size (t.physicalBlock hl n)-1)) hz; omega
      · have := (spec hl n g).1; omega
    obtain ⟨u,hu⟩ := read_exists lk
    have he' := below_max_index (col_read (RootRowsInColumn.column_lt b.boundary_rows)) hb hu
      ((row_of_read hu).symm.trans_lt ((high_cut hl n lk).mp (by omega)))
    exact congrArg₂ Ref.mk hs (by omega)
  · have hi' : i+1 < (Array.size (col t.reduced t.root.column)) := Nat.lt_of_le_of_lt lt (read_lt (read_of_cell t.restored_root))
    obtain ⟨z,hz⟩ := read_exists hi'
    obtain ⟨hj,eq⟩ := spec hl n hi'
    rw [row_of_read hz] at eq
    rw [read,root_cols t hl] at hz
    have hc'' := t.boundary_cap_eq_next hl hc hx hz lt hc' (by rw [he]; exact Row.lt_bump _ _)
      (hnext _ _ (by omega) lt hz)
    rw [hc'',← eq] at hb
    exact previous b.valid hj hb

end Border
end
end WyPto.Chain.Subdivision
