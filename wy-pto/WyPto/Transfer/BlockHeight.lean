import WyPto.Transfer.BandLift

/-!
# Linear growth of a boundary height

The last source column is the same in every block. Its maximum
strictly above the marker is lifted to the new maximum.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Expansion
open WyPto.Mountain (RowIn rowIn_iff rowIn_push_iff_candRow block_column_cand
  rowIn_of_rootRows ref_of_ceiling boundaries_desc)

variable {f : List Nat} {l d n : Nat} {p : Preparation f l} {C K U : Row}

theorem CapTop.ref {A : Mountain} {X : Nat} {refs : List Ref} {B : Row}
    (h : CapTop A X B K) (hl : 1 < l) (hv : MountainValid A)
    (hm : p.boundaries.mapM (Expansion.below A X) = .ok refs) (hb : B ∈ p.boundaries)
    (hg : NoBoundary p C B) (hc : RowIn A X C) (hlt : C < B) :
    referenceAt A refs C = .ok K := by
  obtain ⟨a,ha,hm'⟩ := hc
  obtain ⟨k,hk,hlt',⟨j,y,hy,he⟩,hmax⟩ := ref_of_ceiling ha
    (WyPto.Mountain.ColumnCopyData.column_valid_of hv ha) hm (boundaries_desc p hl) hb
    (fun b hbm hbl => le_of_not_gt (fun hlt => not_lt.mpr (hg _ hbm hlt) hbl))
    ⟨a,ha,hm'⟩ hlt
  have ht : CapTop A X B k := by
    refine ⟨⟨a,ha,j,y,hy,he⟩,hlt',?_⟩
    intro z hz hlt
    obtain ⟨i,x,hx,rfl⟩ := (rowIn_iff ha).mp hz
    exact hmax _ _ hx hlt
  rwa [h.unique ht]

theorem next_maximum (hl : 1 < l)
    (hC : C ∈ p.boundaries) (h1 : 0 < C)
    (hb : Row.bump C (d+1) ∈ p.boundaries) (ht : Row.bump C (d+1) ≤ p.lastTop.row)
    (hg : NoBoundary p C (Row.bump C (d+1)))
    (hU : CapTop p.reduced f.length (Row.bump C (d+1)) U) (hcu : C < U)
    (hK : CapTop (p.physicalBlock hl n) ((p.physicalBlock hl n).size-1)
      (Row.bump C (d+1)) K) :
    CapTop (p.physicalBlock hl (n+1)) ((p.physicalBlock hl (n+1)).size-1)
      (Row.bump C (d+1)) (Row.lift C K U) := by
  obtain ⟨m,x,hm,hx,he⟩ := last_marker hl hC h1 ht
  obtain ⟨refs,_,hmap,st,hist⟩ := p.physicalBlock_step_history hl n
  have hrow := rowIn_of_rootRows p hl st.boundary_rows hm hx
  rw [he] at hrow
  have hk := hK.ref hl st.start_valid hmap hb hg hrow (Row.lt_bump _ _)
  have hul : f.length < p.reduced.size := by rw [p.reduced_size_eq]; omega
  obtain ⟨A,a,col,hs,hn,hr,_,hrun,_⟩ := block_column_cand p hl hist p.root_before_last hul
  have hd : p.reduced[f.length]? = some a.sources :=
    (hs.base_ambient _ hul).symm.trans a.source_column
  have heq : (p.physicalBlock hl (n+1)).size - 1 =
      f.length + (n+1) * (p.reduced.size - 1 - p.root.column) := by
    rw [st.size_eq]; have := p.reduced_size_eq; omega
  rw [heq]
  apply lift_maximum hU hcu (hK.max _ hrow (Row.lt_bump _ _)) hK.below
  intro z hlo hhi
  have hpush : (A.push col)[f.length + (n+1)*(p.reduced.size-1-p.root.column)]? = some col := by
    rw [← hs.size_eq]; simp
  rw [rowIn_iff hr,← rowIn_iff hpush,rowIn_push_iff_candRow a hrun hs.size_eq]
  exact band_lift hl a hd hn hm hx he (by rwa [hs.referenceAt_preserved]) hg hlo hhi

theorem block_height (hl : 1 < l) (hC : C ∈ p.boundaries) (h1 : 0 < C)
    (hb : Row.bump C (d+1) ∈ p.boundaries) (ht : Row.bump C (d+1) ≤ p.lastTop.row)
    (hg : NoBoundary p C (Row.bump C (d+1)))
    (hU : CapTop p.reduced f.length (Row.bump C (d+1)) U) (hcu : C < U)
    (n : Nat) :
    ∃ K, CapTop (p.physicalBlock hl n) ((p.physicalBlock hl n).size-1)
      (Row.bump C (d+1)) K ∧ K.coeff d = U.coeff d + n * (U.coeff d - C.coeff d) := by
  induction n with
  | zero =>
    refine ⟨U,?_,by simp⟩
    rw [p.physicalBlock_zero,p.reduced_size_eq,Nat.add_sub_cancel]
    exact hU
  | succ n ih =>
    obtain ⟨K,hK,he⟩ := ih
    refine ⟨_,next_maximum hl hC h1 hb ht hg hU hcu hK,?_⟩
    rw [Row.coeff_lift_at_or_above hcu.le (Row.jump_le_of_lt_bump hcu.le hU.below),he,Nat.succ_mul]
    omega

end WyPto.Cmp

#print axioms WyPto.Cmp.block_height
