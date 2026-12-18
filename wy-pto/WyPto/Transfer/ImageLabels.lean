import WyPto.Transfer.Images

/-!
# Each label is either in a marker window or an ordinary image
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Chain
open WyPto.Mountain.ColumnCopyData

variable {f : List Nat} {l j k : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {m : Ref} {S T : Row} {x : Cell}

def Source (ctx : Context) (S : Row) (k : Nat) : Prop :=
  ∃ m x, nodeAt ctx.source ctx.x S = some (m,x) ∧
    parentNumber (shiftParent ctx.rootColumn (ctx.width*ctx.block)) (RL x) = k

def Origin (p : Preparation f l) (ctx : Context) (T : Row) (k : Nat) : Prop :=
  (∃ C K e, Movement p ctx C K e ∧ C < T ∧ T ≤ K) ∨
  ∃ S, Source ctx S k ∧ Image p ctx S T

theorem Image.le (hi : Image p ctx S T) : S ≤ T := by
  cases hi with
  | fixed => exact le_rfl
  | lift a hs => exact Row.lift_ge_source a.le hs.1.le

theorem Table.source_of_read (t : Table p ctx c) (h : Recorded p ctx c)
    (hx : t.data.sources[j]? = some x) (he : x.row = stored S)
    (hlt : S < official p.lastTop.row) :
    Source ctx S (parentNumber (shiftParent ctx.rootColumn (ctx.width*ctx.block)) (RL x)) := by
  have hlt' : stored S < p.lastTop.row := by
    simpa only [Classification.stored_official (p.top_row_gt_one h.last).le] using stored_strictMono hlt
  have hu := h.upper
  have hs : ctx.x < p.initial.size := by simp [build_size p.initial_build]; omega
  have ha := Array.getElem?_eq_getElem hs
  have hm : (stored S,x.left) ∈ t.data.sources.toList.map RL := List.mem_map.mpr
    ⟨x,List.mem_of_getElem? (i := j) (by rwa [Array.getElem?_toList]),Prod.ext he rfl⟩
  obtain ⟨y,hy,hey⟩ := List.mem_map.mp ((low_source h.last ha t.source hu hlt').mp hm)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hy
  rw [Array.getElem?_toList] at hi
  have hr : y.row = stored S := congrArg Prod.fst hey
  cases i with
  | zero =>
    cases Option.some.inj (hi.symm.trans (p.initial_valid _ hs).phantom)
    exact absurd hr.symm (Total.stored_pos S).ne'
  | succ i =>
    have hmem : (⟨ctx.x,i+1⟩,y) ∈ realNodes p.initial ctx.x :=
      mem_realNodes_iff.mpr ⟨_,i,ha,hi,rfl⟩
    have hn := JumpLaw.nodeAt_eq_of_mem p.initial_build hmem
    change nodeAt _ _ (official y.row) = _ at hn
    rw [hr,JumpLaw.official_stored] at hn
    refine ⟨_,y,by rw [h.source]; exact hn,?_⟩
    rw [hey,RL,he]

theorem Table.read_of_source (t : Table p ctx c) (h : Recorded p ctx c)
    (hx : nodeAt ctx.source ctx.x S = some (m,x)) (hlt : S < official p.lastTop.row) :
    ∃ (j : Nat) (y : Cell), t.data.sources[j]? = some y ∧ y.row = stored S := by
  have hlt' : stored S < p.lastTop.row := by
    simpa only [Classification.stored_official (p.top_row_gt_one h.last).le] using stored_strictMono hlt
  rw [h.source] at hx
  obtain ⟨hm,hrow⟩ := RowLaw.nodeAt_spec hx
  have hreal := rowIn_of_real hm
  rw [← Classification.stored_official (realNodes_row_one_le p.initial_valid hm),hrow] at hreal
  exact (WyPto.Mountain.rowIn_iff t.source).mp ((low_rows h.last h.upper hlt').mpr hreal)

theorem Table.origin (t : Table p ctx c) (h : Recorded p ctx c)
    (hz : (T,k) ∈ labels c) (hlt : T < official p.lastTop.row) : Origin p ctx T k := by
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hy
  rw [List.getElem?_tail,Array.getElem?_toList] at hi
  obtain ⟨a,ha,hrow,hleft⟩ := candidate_of_copyColumn_cell t.data t.run hi
  have he' : a.row = stored T := by
    obtain ⟨_,A,hb,hc⟩ := h.built
    have hm : (⟨ctx.result.size,i+1⟩,y) ∈ realNodes A ctx.result.size :=
      mem_realNodes_iff.mpr ⟨c,i,hc,hi,rfl⟩
    rw [← show official y.row = T from congrArg Prod.fst he,
      Classification.stored_official (realNodes_row_one_le (build_valid_of_success hb) hm)]
    exact hrow
  have hcode : parentNumber id (RL a) = k := by
    rw [RL,hrow,hleft]; exact congrArg Prod.snd he
  obtain ⟨m,hm,hlo,hhi⟩ := exists_band t.data a.row
  rcases cand_cases t.data hm ha hlo hhi with ⟨heq,hce⟩ | ⟨h1,h2,_⟩ |
      ⟨j,u,hu,h1,_,hlift,hce⟩
  · have heq' := heq.symm.trans he'
    have hc := ParentScan.copy_code (r := ⟨ctx.rootColumn,0⟩) t.data
      (t.data.marker_data m hm).current_at hce
    rw [← hcode,hc]
    exact .inr ⟨T,t.source_of_read h (t.data.marker_data m hm).current_at heq' hlt,
      .fixed (t.marker_fixed h hm heq')⟩
  · have hp : 0 < t.src hm := by
      by_contra! hn
      exact not_lt.mpr (h2.trans_eq (t.data.target_zero hm (le_antisymm hn (Row.zero_le _))))
        ((Row.zero_le _).trans_lt h1)
    obtain ⟨C,K,e,hg,hs,hk⟩ := t.active h hm hp
    refine .inl ⟨C,K,e,hg,?_,?_⟩
    · exact lt_of_not_ge fun hge => not_lt.mpr
        (he'.trans_le ((Classification.stored_mono hge).trans_eq hs.symm)) h1
    · exact le_of_not_gt fun hgt => not_lt.mpr (he'.symm.trans_le (h2.trans_eq hk))
        (stored_strictMono hgt)
  · have hs : 1 ≤ u.row := realNodes_row_one_le p.reduced_valid
      (show (⟨ctx.x,m.index+1+j⟩,u) ∈ realNodes p.reduced ctx.x from
        mem_realNodes_iff.mpr ⟨_,m.index+j,t.source,by rw [show m.index+j+1=m.index+1+j by omega]; exact hu,
          by simp [Nat.add_right_comm]⟩)
    have hus := (Classification.stored_official hs).symm
    have hb : t.Band m (stored (official u.row)) := by
      rw [← hus]
      intro n hn hmn
      exact (Row.lift_ge_source (t.data.marker_data m hm).target_lower h1.le).trans_lt
        (hlift.symm.trans_lt (hhi n hn hmn))
    obtain ⟨V,hv,heq⟩ := t.image h hm hb (h1.trans_eq hus)
    rw [← hus] at heq
    have hvt := JumpLaw.stored_inj (heq.symm.trans (hlift.symm.trans he'))
    subst V
    have hc := ParentScan.copy_code (r := ⟨ctx.rootColumn,0⟩) t.data hu hce
    rw [← hcode,hc]
    exact .inr ⟨_,t.source_of_read h hu hus (hv.le.trans_lt hlt),hv⟩

theorem Recorded.origin (h : Recorded p ctx c)
    (hz : (T,k) ∈ labels c) (hlt : T < official p.lastTop.row) : Origin p ctx T k := by
  obtain ⟨t⟩ := h.table
  exact t.origin h hz hlt

theorem Recorded.image_exists (h : Recorded p ctx c)
    (hx : nodeAt ctx.source ctx.x S = some (m,x)) (hlt : S < official p.lastTop.row) :
    ∃ T k, Image p ctx S T ∧ (T,k) ∈ labels c := by
  obtain ⟨t⟩ := h.table
  obtain ⟨j,y,hy,he⟩ := t.read_of_source h hx hlt
  have witness : ∀ {i : Nat} {z : Cell} {T : Row}, c[i]? = some z → z.row = stored T →
      Image p ctx S T → ∃ T k, Image p ctx S T ∧ (T,k) ∈ labels c := by
    intro i z T hz hr hi
    have hm := h.label hz (by rw [hr]; exact JumpLaw.one_le_stored _)
    rw [cellLabel,hr,JumpLaw.official_stored] at hm
    exact ⟨_,_,hi,hm⟩
  obtain ⟨a,ha,hlo,hhi⟩ := exists_band t.data (stored S)
  have hle : a.index ≤ j := by
    by_contra! hgt
    exact not_lt.mpr hlo (he.symm.trans_lt
      (t.data.source_valid.rows_strict _ _ _ _ hy (t.data.marker_data _ ha).current_at hgt))
  rcases hle.eq_or_lt with rfl | hlt
  · have he' : t.src ha = stored S :=
      (congrArg Cell.row (Option.some.inj
        ((t.data.marker_data a ha).current_at.symm.trans hy))).trans he
    obtain ⟨i,z,_,hz,hzr,_⟩ := t.data.physical_marker_read t.run ha
    exact witness hz (hzr.trans he') (.fixed (t.marker_fixed h ha he'))
  have hnb : ∀ u, a.index < u → u ≤ j → u ∉ t.data.bucket.map Ref.index := by
    intro u hu hu' hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    have higher := hhi b hb hu
    rw [← he] at higher
    rcases hu'.eq_or_lt with rfl | lt
    · exact higher.ne (congrArg Cell.row (Option.some.inj
        (hy.symm.trans (t.data.marker_data b hb).current_at)))
    exact not_lt.mpr (t.data.source_valid.rows_strict _ _ _ _
      (t.data.marker_data b hb).current_at hy lt).le higher
  obtain ⟨T,himg,hr⟩ := t.image h ha hhi
    ((t.data.source_valid.rows_strict _ _ _ _ (t.data.marker_data _ ha).current_at hy hlt).trans_eq he)
  obtain ⟨z,hz,hze⟩ := candRow_of_contour_source t.data t.ready ha hy hlt hnb
  obtain ⟨i,u,hu,huz,_⟩ := copyColumn_cell_of_candidate t.data t.run hz
  rw [he] at hze
  exact witness hu (huz.trans (hze.trans hr)) himg

end WyPto.Cmp

#print axioms WyPto.Cmp.Recorded.origin
#print axioms WyPto.Cmp.Recorded.image_exists
