import WyPto.Transfer.LowSource

/-!
# Exact boundary location for every fresh ascending item
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Chain
open WyPto.Mountain (RowIn)

variable {f : List Nat} {l X n d : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {C K : Row}

structure PhysicalSite (p : Preparation f l) (ctx : Context) (c : Column) : Prop
    extends CopySite p ctx c where
  read : ∃ n, ctx.block = n+1 ∧
    let A := p.physicalBlock last n
    ctx.result[ctx.boundary]? = A[A.size-1]?

theorem physicalSite_of_splice (hl : 1 < l) (hn : 0 < n) (hx : f.length < X)
    (hc : (p.spliceMountain hl n)[X]? = some c) :
    PhysicalSite p (ctxAt p.initial p.root.column f.length
      ((p.spliceMountain hl n).extract 0 X) X) c := by
  have h := copySite_of_splice hl hn hx hc
  let w := f.length - p.root.column
  let b := (X-f.length-1) / w
  have hw : 0 < w := Nat.sub_pos_of_lt p.root_before_last
  have hX := (Array.getElem?_eq_some_iff.mp hc).1
  rw [p.spliceMountain_size,Splice.blockWidth] at hX
  have hb : b < n := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold w; omega)
  have hle : b * w ≤ X-f.length-1 := Nat.div_mul_le_self _ _
  have hlt : f.length + b*w < X := by omega
  refine ⟨h,b,by simp [ctxAt,blockOf,not_le.mpr hx,b,w],?_⟩
  have hx' : f.length + b*w < (p.spliceMountain hl n).size := by
    rw [p.spliceMountain_size,Splice.blockWidth]; unfold w at *; omega
  have hq : p.root.column + w * (b+1) = f.length+b*w := by
    rw [Nat.mul_succ,Nat.mul_comm w b]; have := p.root_before_last; unfold w; omega
  have he : (p.physicalBlock hl b).size = f.length+b*w+1 := p.physicalBlock_size hl b
  change ((p.spliceMountain hl n).extract 0 X)[p.root.column + w *
    blockOf p.root.column f.length X]? = (p.physicalBlock hl b)[(p.physicalBlock hl b).size-1]?
  rw [show blockOf p.root.column f.length X = b+1 by simp [blockOf,not_le.mpr hx,b,w],
    hq,he,Nat.add_sub_cancel,Array.getElem?_extract,if_pos (by omega),Nat.zero_add]
  exact (Expansion.PreservesColumns.pop_prefix (p.physicalBlock hl n) _ hx').symm.trans
    (preserved_until p hl hb.le _ (by omega))

theorem official_delta (h1 : 1 ≤ C) (hle : C ≤ K) (hk : K < Row.bump C (d+1)) :
    (official K).coeff d - (official C).coeff d = K.coeff d - C.coeff d := by
  have hj := Row.jump_le_of_lt_bump hle hk
  rw [← Classification.stored_official h1,← Classification.stored_official (h1.trans hle),
    JumpLaw.jump_stored] at hj
  have he := stored_diff hj
  rw [Classification.stored_official h1,Classification.stored_official (h1.trans hle)] at he
  exact he.symm

theorem PhysicalSite.fresh (h : PhysicalSite p ctx c) : FreshHeight p ctx := by
  intro d it hit hn hb r x hr hv
  obtain ⟨b,y,ht,htarget,hle,hK⟩ := h.fresh_target hit hn hb hr hv
  have hp := h.lift_positive h.positive hit hr
  refine ⟨b,y,ht,htarget,hp,?_⟩
  have hcap := h.fresh_cap hit hn hb hr hv
  obtain ⟨hm,hi,_⟩ := RowLaw.topIn_spec hr
  have hmem := h.root_member hm (reach_lt hit _ hi)
  have h1 : 1 ≤ x.row := realNodes_row_one_le (build_valid_of_success h.run.top.build) hm
  have hle' := h.no_inner_boundary hit hr _ (show p.lastTop.row ∈ p.boundaries from List.mem_cons_self)
    (row_lt_of_official (p.top_row_gt_one h.last).le (reach_lt hit _ hi))
  obtain ⟨U,hU,hcu,he⟩ := h.last_top hit hr hle'
  obtain ⟨n,hblock,hread⟩ := h.read
  obtain ⟨K,htop,hcoeff⟩ := block_height h.last hmem (Row.zero_lt_one.trans_le h1) hcap hle'
    (h.no_inner_boundary hit hr) hU hcu n
  have heq : K = y.row := by
    apply CapTop.unique _ hK
    exact ⟨by rw [WyPto.Mountain.RowIn,hread]; exact htop.mem,htop.below,
      fun z hz => htop.max _ (by rw [WyPto.Mountain.RowIn,hread] at hz; exact hz)⟩
  subst K
  have hd := official_delta h1 hle hK.below
  have hd' := official_delta h1 hcu.le hU.below
  have hy := RowLaw.coeff_le_of_inRegion hi ((cap_region hi h1 hle).mpr hK.below)
    (official_mono h1 hle)
  have hx := RowLaw.coeff_le_of_inRegion hi ((cap_region hi h1 hcu.le).mpr hU.below)
    (official_mono h1 hcu.le)
  have hm' : (official y.row).coeff d - (official x.row).coeff d =
      ((official U).coeff d - (official x.row).coeff d) * (n+1) := by
    have hu : x.row.coeff d ≤ U.coeff d := CutPredMD.coeff_le_of_le_agree hcu.le
      (fun k hk => Row.jump_le_iff.mp (Row.jump_le_of_lt_bump hcu.le hU.below) k hk)
    rw [hd,hd',hcoeff,Nat.mul_succ,Nat.mul_comm _ n]; omega
  dsimp only [liftBy]
  rw [he,hblock,← Int.ofNat_sub hx,← Nat.cast_mul,← hm']
  change (official x.row).coeff d ≤ _ at hy
  omega

theorem PhysicalSite.start (h : PhysicalSite p ctx c) : CleanStart p ctx :=
  h.clean_start h.fresh

end WyPto.Cmp

#print axioms WyPto.Cmp.PhysicalSite.fresh
#print axioms WyPto.Cmp.PhysicalSite.start
