import WyPto.Transfer.Physical

/-! The literal root rows in an arbitrary completed boundary. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

theorem row_le_iff (h : MountainValid A) (hi : i < (col A p).size)
    (hj : j < (col A p).size) : row A p i ≤ row A p j ↔ i ≤ j :=
  ⟨fun he => le_of_not_gt (fun gt => not_lt_of_ge he (row_strict h gt hi)),
    fun e => e.eq_or_lt.elim (fun h => h ▸ le_refl _) (fun lt => (row_strict h lt hj).le)⟩

theorem row_lt_iff (h : MountainValid A) (hi : i < (col A p).size)
    (hj : j < (col A p).size) : row A p i < row A p j ↔ i < j :=
  lt_iff_lt_of_le_iff_le (row_le_iff h hj hi)

theorem root_lt (t : Preparation f l) : t.root.column < t.reduced.size := by
  rw [t.reduced_size_eq]
  exact (t.root_before_last).trans (Nat.lt_succ_self _)

theorem root_base (t : Preparation f l) (hl : 1 < l) (n : Nat) :
    col (t.physicalBlock hl n) t.root.column = col t.reduced t.root.column := by
  simp only [col,(t.physicalBlock_ready hl n).base_preserved _ (root_lt t)]

theorem bound_col (t : Preparation f l) (hl : 1 < l) (n : Nat) :
    t.root.column + (n+1)*(f.length - t.root.column) = (t.physicalBlock hl n).size-1 := by
  rw [(t.physicalBlock_ready hl n).size_eq,t.reduced_block_width]; omega

theorem same_left (b : build v = .ok A) {q k : Nat}
    (hx : read A p (i+1) = some x) (hy : read A q (k+1) = some y)
    (hl : x.left = some r) (hr : y.left = some s)
    (hc : r.column = s.column) (he : x.row = y.row) : r = s := by
  suffices ∀ {p i q k : Nat} {x y : Cell} {r s : Ref}, read A p (i+1) = some x →
      read A q (k+1) = some y → x.left = some r → y.left = some s →
      r.column = s.column → x.row = y.row → s.index ≤ r.index by
    exact congrArg₂ Ref.mk hc (le_antisymm (this hy hx hr hl hc.symm he.symm)
      (this hx hy hl hr hc he))
  intro p i q k x y r s hx hy hl hr hc he
  have h := raw_of_left b hx hl
  have g := raw_of_left b hy hr
  have lt : row A s.column s.index < y.row :=
    (Row.lt_bump _ _).trans_eq ((row_parent b hy hr).symm.trans (row_of_read hy))
  by_contra! ht
  obtain ⟨_,_,_,_,_,_,hz⟩ := g
  have hs := read_lt (read_of_cell hz)
  rw [← hc] at hs lt
  have le := (raw_law b h).2.2 (show r.index+1 < _ from by exact Nat.lt_of_le_of_lt ht hs)
  rw [← he,← row_of_read hx] at lt
  exact not_lt_of_ge (le.trans ((row_le_iff (build_valid_of_success b)
    (show r.index+1 < _ from Nat.lt_of_le_of_lt ht hs) hs).mpr ht)) lt

def Has (A : Mountain) (p : Nat) (S : Row) := ∃ i, i < (col A p).size ∧ row A p i = S

theorem high_mem {T : Row} {k : Nat} :
    (T,k) ∈ edgeCodes (highPart (t.lastTop.row) (col A p)) ↔
      t.lastTop.row ≤ T ∧ ∃ i x, read A p i = some x ∧
        x.row = T ∧ parentNumber id (RL x) = k := by
  simp only [edgeCodes, highPart, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl,he⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨h,i,x,by simpa [read] using hi,rfl,he⟩
  · rintro ⟨le,i,x,hx,rfl,he⟩
    exact ⟨x,⟨List.mem_iff_getElem?.mpr ⟨i,by simpa [read] using hx⟩,le⟩,rfl,he⟩

theorem high_iff (t : Preparation f l) (hl : 1 < l) (n : Nat) {S : Row} (h : t.lastTop.row ≤ S) :
    let A := t.physicalBlock hl n
    Has A (A.size-1) S ↔ Has t.reduced t.root.column S := by
  intro A
  have hh (B : Mountain) (q : Nat) : Has B q S ↔
      ∃ k, (S,k) ∈ edgeCodes (highPart t.lastTop.row (col B q)) := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨x,hx⟩ := read_exists hi
      exact ⟨_,high_mem.mpr ⟨h,i,x,hx,(row_of_read hx).symm,rfl⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨_,i,x,hx,rfl,_⟩ := high_mem.mp hk
      exact ⟨i,read_lt hx,row_of_read hx⟩
  rw [hh,hh,high_boundary]

theorem root_has (t : Preparation f l) (hl : 1 < l) (n : Nat)
    (hi : i < (col t.reduced t.root.column).size) :
    let A := t.physicalBlock hl n
    Has A (A.size-1) (row t.reduced t.root.column i) := by
  intro A
  rcases le_or_gt i t.root.index with le|gt
  · obtain ⟨x,hx⟩ := read_exists hi
    rw [row_of_read hx]
    rw [read,root_cols t hl] at hx
    obtain ⟨r,y,hy,hr,he⟩ := (t.physicalBlock_ready hl n).boundary_rows
      (col_read (show t.root.column < t.initial.size by
        simp [build_size t.initial_build]; have := t.root_before_last; omega)) hx le
    rw [← hr]
    exact ⟨_,read_lt (read_of_cell hy),(row_of_read (read_of_cell hy)).trans he⟩
  exact (high_iff t hl n ((root_high hl hi).mp gt)).mpr ⟨_,hi,rfl⟩

end
end WyPto.Chain.Subdivision
