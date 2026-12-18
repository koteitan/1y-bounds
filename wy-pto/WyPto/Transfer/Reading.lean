import WyPto.Transfer.Grid

/-! Read just the parent columns at the first possible disagreement.
Only the columns strictly before the source and target are shared. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

open ParentScan

def number (e : Edge) := e.1.column+1

theorem parent_edges (hv : MountainValid A) (hp : 0 < p) (hs : p < A.size) :
    parents (col A p) = 0 :: (edges (col A p)).map number := by
  have cv := col_valid hv hs
  have hc : (col A p).toList = phantom :: (col A p).toList.tail := by
    have h : (col A p).toList[0]? = some phantom := by simpa using cv.phantom
    generalize (col A p).toList = xs at h ⊢
    cases xs <;> simp_all only [List.getElem?_nil,reduceCtorEq,List.getElem?_cons_zero,
      Option.some.injEq,List.tail_cons]
  unfold parents edges
  conv => lhs; rw [hc]
  simp only [List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_tail,Array.getElem?_toList] at hi
  obtain ⟨s,he⟩ := cv.stored_exists _ _ hi (Nat.succ_pos _) hp
  simp [parentNumber,number,tag,RL,he]

theorem chain_numbers (A : Mountain) (p i j : Nat) :
    (chain (steps A p) i j).map number =
      List.replicate (chain (steps A p) i j).length (p+1) := by
  have h : ∀ e ∈ chain (steps A p) i j, number e = p+1 := by
    intro e he
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    rfl
  generalize chain (steps A p) i j = xs at *
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.length_cons,List.replicate_succ,h _ List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

namespace Stage
variable (b : Stage t hl n)

theorem piece_numbers (ha : build v = .ok A) (hs : Same t.reduced A p)
    (ht : Same b.out B (p+b.shift)) (hp : 0 < p)
    (hx : read A p i = some x) (hy : read A p (i+1) = some y) :
    (b.action.send B (tag y)).map number =
      List.replicate (gapCount A b.out t.root b.shift p b.refs [RL x,RL y])
        (code t.root b.shift y) ++ [code t.root b.shift y] := by
  have cv := col_valid (build_valid_of_success ha) (read_column hx)
  obtain ⟨s,he⟩ := cv.stored_exists _ _ hy (Nat.succ_pos _) hp
  obtain ⟨lt,z,hz,_⟩ := cv.stored_valid _ _ _ hy he
  have hr := read_of_cell hz
  have hr' : read t.reduced s.column s.index = some z := by rw [read,hs.at_col lt]; exact hr
  have hi := read_lt hr'
  have hs' := read_column hr'
  have sh := b.shape _ hs'
  have lt' : b.action.dest s.column < p+b.shift := by
    rw [b.block.shift,shiftParent]; split <;> omega
  rw [Map.send_change b.action _ (show col B (b.action.dest (tag y).1.column) =
      col b.out (b.action.dest (tag y).1.column) by simp only [tag,he,Option.getD_some]; exact (ht.at_col lt').symm)]
  have hm : markerVia A t.root p x.row s = true ↔ degree y.row = 0 ∧ Active t.reduced t.root s := by
    have hy' : degree y.row = 0 ↔ z.row = x.row := by
      have hh : row A p (i+1) = Row.B (row A p i) (row A s.column s.index) :=
        (raw_law ha (raw_of_left ha hy he)).2.1
      rw [← row_of_read hy,hh,Row.B,degree_bump,Row.jump_eq_zero,row_of_read hx,row_of_read hr,eq_comm]
    have hz' : lookup t.reduced s = .ok z :=
      lookup_ok_iff.mpr (cellAt_ok_iff.mp (cell_of_read hr'))
    rw [markerVia_congr hs.symm]
    simp only [markerVia,if_pos lt,hz',Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
      List.mem_range,weakReaches_forward_iff lt.le,hy',Active,Nat.lt_succ_iff]
  have co : code t.root b.shift y = b.action.dest s.column + 1 := by
    simp [code,parentNumber,RL,he,action]
  rw [co]
  simp only [Map.send, tag, he, Option.getD_some,List.map_append,List.map_singleton,number]
  congr 1
  by_cases hit : markerVia A t.root p x.row s = true
  · obtain ⟨hd,hact⟩ := hm.mp hit
    obtain ⟨lit,ref⟩ := b.active hs' hi hact
    have heq : row t.reduced s.column s.index = x.row := by
      have h := (raw_law ha (raw_of_left ha hy he)).2.1
      change row A p (i+1) = Row.B (row A p i) _ at h
      rw [← row_of_read hy,h,Row.B,degree_bump,Row.jump_eq_zero,row_of_read hx,row_of_read hr] at hd
      exact (row_of_read hr').trans hd.symm
    rw [heq] at ref lit
    rw [if_pos hd,chain_numbers]
    congr 1
    have e := b.dest hact.le
    obtain ⟨v',hv'⟩ := physical_build t hl (n+1)
    have count := fill_count hv' (sh.last_ge hi) (sh.last_lt hi)
    change (fillCells _ _ (b.action.image b.out s.column s.index)
      (b.action.endpoint b.out s)).length = _ at count
    rw [← count,lit]
    simp only [gapCount,RL,he,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,hit,if_true,ref,e,col]
  · have hz' : gapCount A b.out t.root b.shift p b.refs [RL x,RL y] = 0 := by
      simp [gapCount,RL,he,hit]
    rw [hz',List.replicate_zero]
    split
    · rename_i hd
      have hn : ¬ Active t.reduced t.root s := fun h => hit (hm.mpr ⟨hd,h⟩)
      rw [b.inactive hs' hi hn,chain_self]; rfl
    · rfl

theorem read_edges (ha : build v = .ok A) (hs : Same t.reduced A p)
    (ht : Same b.out B (p+b.shift)) (hp : 0 < p) (hlen : p < A.size) :
    copiedParents A b.out t.root b.shift p b.refs (col A p) =
      0 :: (((edges (col A p)).flatMap (b.action.send B)).map number) := by
  have aux (xs : List Cell) (i : Nat) (x : Cell) (hx : read A p i = some x)
      (he : (col A p).toList.drop (i+1) = xs) :
      inserted A b.out t.root b.shift p b.refs x xs ++
        scan A b.out t.root b.shift p b.refs xs =
      ((xs.map tag).flatMap (b.action.send B)).map number := by
    induction xs generalizing i x with
    | nil => rfl
    | cons y ys ih =>
      have hy : read A p (i+1) = some y := by
        have := congrArg (fun xs => xs[0]?) he
        simpa [read,List.getElem?_drop] using this
      have hd : (col A p).toList.drop (i+1+1) = ys := by
        rw [← List.drop_drop,he]; rfl
      rw [List.map_cons,List.flatMap_cons,List.map_append,b.piece_numbers ha hs ht hp hx hy,
        List.append_assoc,← ih _ _ hy hd,scan,inserted]
      rfl
  have hx : read A p 0 = some phantom := (col_valid (build_valid_of_success ha) hlen).phantom
  have hr : (col A p).toList = phantom :: (col A p).toList.tail := by
    have h : (col A p).toList[0]? = some phantom := by simpa [read] using hx
    generalize (col A p).toList = xs at h ⊢
    cases xs <;> simp_all only [List.getElem?_nil,reduceCtorEq,List.getElem?_cons_zero,
      Option.some.injEq,List.tail_cons]
  rw [← scan_eq]
  conv => lhs; rw [hr,scan]
  rw [aux _ 0 _ hx (by simp)]
  rfl

end Stage
end
end WyPto.Chain.Subdivision
