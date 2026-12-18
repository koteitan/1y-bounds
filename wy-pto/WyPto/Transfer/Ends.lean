import WyPto.Transfer.Stage

/-! Physical starts and effective ends in an interior column. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

namespace Stage
variable (b : Stage t hl n)
local notation "F" => Frame.ofMountain t.reduced

theorem end_read (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) (o : b.Occ (node _ _ _ hp hi)) :
    read b.out (b.action.dest p) (b.action.last p i) = some o.read.outputCell := by
  have hr := o.output_read
  rw [b.occ_ref hp hi h o] at hr
  exact read_of_cell hr

theorem bottom (hp : p < t.reduced.size) (h : t.root.column < p) :
    b.action.pos p 1 = 1 := by
  have hi : 0 < (col t.reduced p).size :=
    Nat.zero_lt_of_lt (col_valid t.reduced_valid hp).size_ge_two
  let o := b.occ (node _ _ _ hp hi) h
  rw [b.pos_occ hp hi h o]
  exact congrArg Nat.succ (EffectiveCopyRead.output_index_zero o.read)

private theorem bottom_unchanged (hp : p < t.reduced.size) (hi : 1 < (col t.reduced p).size)
    (o : b.Occ (node _ _ _ hp hi)) (hn : ¬ BucketMem t.marked p ⟨p,1⟩) :
    o.read.outputCell.row = row t.reduced p 1 := by
  have hm : o.read.marker.index = 0 := by
    have ht : o.read.marker.index ≤ 1 := o.read.marker_before
    by_contra ne
    have he : o.read.marker = ⟨p,1⟩ :=
      congrArg₂ Ref.mk (o.data.marker_columns _ o.read.marker_mem) (le_antisymm ht (Nat.pos_of_ne_zero ne))
    exact hn (he ▸ o.read.marker_mem)
  have hc : (o.data.marker_data o.read.marker o.read.marker_mem).current = phantom :=
    Option.some.inj ((o.data.marker_data o.read.marker o.read.marker_mem).current_at.symm.trans
      (by rw [hm]; exact o.data.source_valid.phantom))
  have hz : (o.data.marker_data o.read.marker o.read.marker_mem).current.row = 0 :=
    congrArg Cell.row hc
  rw [o.read.output_row,o.data.target_zero o.read.marker_mem hz, hz,Row.lift_identity (Row.zero_le _)]
  exact node_height hp hi

theorem starts (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (h : t.root.column < p) :
    b.action.pos p i ≤ b.action.last p i ∧
    (BucketMem t.marked p ⟨p,i⟩ → b.action.image b.out p i = row t.reduced p i) ∧
    (¬ BucketMem t.marked p ⟨p,i⟩ → b.action.last p i = b.action.pos p i) := by
  have hv := (t.physicalBlock_ready hl (n+1)).valid
  have hd := b.dest_lt hp
  let o := b.occ (node _ _ _ hp hi) h
  have ht := b.end_read hp hi h o
  have ht' := read_lt ht
  have hh : row t.reduced p i ≤ row b.out (b.action.dest p) (b.action.last p i) := by
    rw [row_of_read ht,← node_height hp hi]
    exact o.read.source_row_le_output
  suffices (BucketMem t.marked p ⟨p,i⟩ →
        b.action.pos p i < (col b.out (b.action.dest p)).size ∧
          b.action.image b.out p i = row t.reduced p i) ∧
      (¬ BucketMem t.marked p ⟨p,i⟩ → b.action.last p i = b.action.pos p i) by
    refine ⟨?_,fun hm => (this.1 hm).2,this.2⟩
    by_cases hm : BucketMem t.marked p ⟨p,i⟩
    · exact (row_le_iff hv (this.1 hm).1 ht').mp ((this.1 hm).2.trans_le hh)
    exact (this.2 hm).ge
  cases i with
  | zero =>
    simp only [Map.last,b.bottom hp h,b.zero, Nat.sub_self]
    exact ⟨fun _ => ⟨Nat.zero_lt_of_lt (col_valid hv hd).size_ge_two,by
      simp [Map.image,b.zero,(first_rows hv hd).1,(first_rows t.reduced_valid hp).1]⟩,fun _ => trivial⟩
  | succ i =>
    have lo : i < (col t.reduced p).size := Nat.lt_of_succ_lt hi
    let u := b.occ (node _ _ _ hp lo) h
    have hU := node_upper hp hi
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · have hl' := (col_valid hv hd).size_ge_two
      refine ⟨fun _ => ⟨by rw [b.bottom hp h]; exact hl',?_⟩,fun hn => ?_⟩
      · simp [Map.image,b.bottom hp h,(first_rows hv hd).2,(first_rows t.reduced_valid hp).2]
      · rw [b.bottom hp h]
        exact row_inj hv ht' hl' (((row_of_read ht).trans (b.bottom_unchanged hp hi o hn)).trans
          ((first_rows t.reduced_valid hp).2.trans (first_rows hv hd).2.symm))
    have hmap {z : Cell}
        (hc : cellAt b.out ⟨u.outputRef.column,u.outputRef.index+1⟩ = .ok z) :
        read b.out (b.action.dest p) (b.action.pos p (i+1)) = some z := by
      rw [b.pos_occ hp lo h u,← (show u.outputRef.column = b.action.dest p from
        congrArg Ref.column (b.occ_ref hp lo h u))]
      exact read_of_cell hc
    have hreal : Frame.Real (node _ _ _ hp lo) := pos
    constructor
    · intro hm
      obtain ⟨z,hz,e⟩ := u.upper_physical_row_of_marked hl hreal hU hm
      exact ⟨read_lt (hmap hz),((row_of_read (hmap hz)).trans e).trans (node_height hp hi)⟩
    · intro hn
      obtain ⟨z,hz,e⟩ := u.effective_upper_row_all hl hreal o hU (by
        intro bad
        obtain ⟨m,hm,eq⟩ := List.mem_map.mp bad
        have he : m = ⟨p,i+1⟩ := congrArg₂ Ref.mk (o.data.marker_columns m hm) eq
        exact hn (he ▸ hm))
      exact row_inj hv ht' (read_lt (hmap hz))
        ((row_of_read ht).trans ((row_of_read (hmap hz)).trans e).symm)

end Stage
end
end WyPto.Chain.Subdivision
