import WyPto.Transfer.Border
import OmegaY.Expansion.ActualRootEndpointScale
import OmegaY.Expansion.ActualAllUpperLift
import OmegaY.Expansion.ActualLowEffectiveCandidate

/-! Positions in one actual block. The last image of each interior
node is the effective occurrence recorded by the execution. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

structure Stage (t : Preparation f l) (hl : 1 < l) (n : Nat) where
  refs : List Ref
  selected : t.boundaries.mapM (below (t.physicalBlock hl n) ((t.physicalBlock hl n).size-1)) =
    .ok refs
  state : DynamicBlockState t (n+1) (t.physicalBlock hl n) refs t.reduced.size
    (t.physicalBlock hl (n+1))
  history : CopyRunHistory t (n+1) (t.physicalBlock hl n) refs t.reduced.size
    (t.physicalBlock hl (n+1))

def stage (t : Preparation f l) (hl : 1 < l) (n : Nat) : Stage t hl n :=
  Classical.choice (by
    obtain ⟨r,_,s,h,g⟩ := t.physicalBlock_step_history hl n
    exact ⟨⟨r,s,h,g⟩⟩)

namespace Stage
variable (b : Stage t hl n)
local notation "F" => Frame.ofMountain t.reduced

abbrev out (_ : Stage t hl n) := t.physicalBlock hl (n+1)
abbrev base (_ : Stage t hl n) := t.physicalBlock hl n
abbrev shift (_ : Stage t hl n) := (n+1)*(f.length - t.root.column)

abbrev Occ (u : (F).Node) :=
  EffectiveCopyOccurrence t (n+1) b.base b.refs u b.out

def occ (u : (F).Node) (h : t.root.column < u.1.val) : b.Occ u :=
  Classical.choice (b.state.prior_effective_occurrence b.history hl h u.1.isLt)

def after (p i : Nat) : Nat :=
  if hp : p < t.reduced.size then
    if hi : i < (col t.reduced p).size then
      if h : t.root.column < p then (b.occ (node _ _ _ hp hi) h).outputRef.index+1
      else 0
    else 0
  else 0

def action : Map where
  dest := shiftParent t.root.column b.shift
  pos p := if p < t.root.column then id else if p = t.root.column then Border.slot t hl n
    else fun i => match i with | 0 => 0 | j+1 => b.after p j

theorem dest (hp : t.root.column ≤ p) : b.action.dest p = p+b.shift := by
  simp [action,shiftParent,hp]

theorem dest_root : b.action.dest t.root.column = b.base.size-1 :=
  (b.dest le_rfl).trans (bound_col t hl n)

theorem dest_lt (hp : p < t.reduced.size) : b.action.dest p < b.out.size := by
  rw [t.reduced_size_eq] at hp
  simp only [action,shiftParent,out,shift,t.physicalBlock_size,Splice.blockWidth]
  split <;> omega

theorem zero (p : Nat) : b.action.pos p 0 = 0 := by
  simp only [action]
  split
  · rfl
  split
  · exact Border.zero t hl n
  rfl

theorem root_pos (i : Nat) : b.action.pos t.root.column i = Border.slot t hl n i := by
  simp [action]

theorem pos_occ (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) (o : b.Occ (node _ _ _ hp hi)) :
    b.action.pos p (i+1) = o.outputRef.index+1 := by
  simp only [action,not_lt_of_ge h.le,if_false,h.ne',after,dif_pos hp,dif_pos hi,dif_pos h]
  rw [((b.occ _ h).unique o).1]

theorem occ_ref (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) (o : b.Occ (node _ _ _ hp hi)) :
    o.outputRef = ⟨b.action.dest p,b.action.last p i⟩ := by
  apply congrArg₂ Ref.mk
  · rw [b.dest h.le]
    exact o.source_column.trans (by rw [t.reduced_block_width]; rfl)
  · rw [Map.last,b.pos_occ hp hi h o,Nat.add_sub_cancel]
    rfl

theorem boundary_col : col b.out (b.action.dest t.root.column) = col b.base (b.base.size-1) := by
  rw [b.dest_root]
  simp only [col,b.state.start_preserved _ (RootRowsInColumn.column_lt b.state.boundary_rows)]

theorem root_shape : b.action.Shape t.reduced b.out t.root.column where
  zero := b.zero _
  end_eq := by rw [b.root_pos,b.boundary_col,Border.end_eq]
  strict i hi := by rw [b.root_pos,b.root_pos]; exact Border.strict hl n hi
  deg i hi := by
    rw [b.root_pos]
    change degree (((col _ _)[_]?.getD phantom).row) = _
    rw [b.boundary_col]
    exact congrArg degree (Border.spec hl n hi).2

theorem root_endpoint (hi : i < (col t.reduced t.root.column).size)
    (e : EffectiveRootEndpoint t b.base b.refs
      (node t.reduced _ i (root_lt t) hi) b.out) :
    e.reference = ⟨b.action.dest t.root.column,b.action.last t.root.column i⟩ := by
  rw [b.dest_root,Map.last,b.root_pos]
  have hv := b.state.start_valid
  cases e with
  | selected u =>
    have lt := u.source_below_lastTop
    rw [node_height] at lt
    have hle := le_of_not_gt (fun gt => not_lt_of_ge ((root_high hl hi).mp gt) lt)
    have he := u.start_query
    rw [node_height,Border.chosen hl n hi hle b.selected] at he
    have hr := read_of_cell u.start_read
    rw [u.reference_column] at hr
    have hj := b.root_shape.last_lt hi
    rw [b.boundary_col,Map.last,b.root_pos] at hj
    exact congrArg₂ Ref.mk u.reference_column (row_inj hv (read_lt hr) hj
      ((row_of_read hr).trans (Except.ok.inj he).symm))
  | highTail u =>
    have gt := u.source_high
    rw [node_height] at gt
    rw [Border.high_single hl n hi ((root_high hl hi).mpr gt),Nat.add_sub_cancel]
    have hr := read_of_cell u.start_read
    rw [u.reference_column] at hr
    obtain ⟨lt,he⟩ := Border.spec hl n hi
    have hh := u.target_row
    rw [node_height] at hh
    exact congrArg₂ Ref.mk u.reference_column (row_inj hv (read_lt hr) lt
      (((row_of_read hr).trans hh).trans he.symm))

end Stage
end
end WyPto.Chain.Subdivision
