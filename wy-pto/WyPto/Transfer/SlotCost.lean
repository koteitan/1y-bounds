import WyPto.Transfer.WindowCost

/-!
# Paying for successive slots out of the clean item's offset
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Chain

structure CopySite {f : List Nat} {l : Nat} (p : Preparation f l)
    (ctx : Context) (c : Column) : Prop extends Recorded p ctx c where
  positive : ctx.block ≠ 0
  boundary_build : ∃ s A, build s = .ok A ∧
    realNodes ctx.result ctx.boundary = realNodes A ctx.boundary

variable {f : List Nat} {l X n d j k g : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {T : Row}

theorem copySite_of_splice (hl : 1 < l) (hn : 0 < n) (hx : f.length < X)
    (hc : (p.spliceMountain hl n)[X]? = some c) :
    CopySite p (ctxAt p.initial p.root.column f.length
      ((p.spliceMountain hl n).extract 0 X) X) c := by
  have hr := recorded_of_splice hl hn hx hc
  obtain ⟨a⟩ := localCopy_of_splice p hl hx (fun _ _ => rfl) hc
  refine ⟨hr,?_,?_⟩
  · intro hz
    have hb := local_block a
    change blockOf _ _ _ = 0 at hz
    rw [hz,Nat.zero_mul] at hb
    have := a.upper
    have := a.dest
    omega
  · obtain ⟨out,A,hD,_,_,hb,_⟩ := Expansion.expand_total_canonical (build_success_legal p.initial_build) n
    rw [p.expandDiagram_eq_spliceMountain hl hn] at hD
    cases Except.ok.inj hD
    refine ⟨out,_,hb,CutPredMD.realNodes_extract ?_⟩
    have h := hr.run.xgt
    have hs := hr.run.size
    simp only [ctxAt,Array.size_extract,Context.boundary] at h hs ⊢
    omega

theorem reach_target_zero {τ : Row} (hit : Reach ctx τ d it) :
    RowLaw.ZeroBelow (d-1) it.target := by
  cases hit with
  | base hp =>
    obtain ⟨k,j,_,_,he⟩ := RowLaw.mem_lowerItems hp
    cases he
    exact RowLaw.slot_zeroBelow _ _ _
  | child _ hc ha =>
    obtain ⟨_,he⟩ := (childItemsO_targets hc).1 _ ha
    rw [he]
    exact RowLaw.slot_zeroBelow _ _ _

theorem Cost.mono (h : Cost ctx T g) (hle : g ≤ k) : Cost ctx T k := by
  obtain ⟨u,hu,ht,he⟩ := h
  exact ⟨u,hu,ht,he.trans hle⟩

theorem Cost.bump (h : Cost ctx T g) (d : Nat) : Cost ctx (Row.bump T d) (g+1) := by
  obtain ⟨u,hu,ht,he⟩ := h
  refine ⟨u,hu,?_,?_⟩ <;> rw [RowLaw.stored_bump]
  · exact ht.trans (Row.lt_bump _ _).le
  · exact (WyPto.Mountain.exc_bump_le ht d).trans (Nat.succ_le_succ he)

theorem Cost.slots (h : Cost ctx (slot (d+2) T j) g) (k : Nat) :
    Cost ctx (slot (d+2) T (j+k)) (g+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc,← RowLaw.bump_slot]
    exact ih.bump _

theorem CopySite.slot (h : CopySite p ctx c) {u : Ref × Cell}
    (ht : topIn ctx.result ctx.boundary (d+2) T = some u)
    (hj : j ≤ (official u.2.row).coeff d) : Cost ctx (Official.slot (d+2) T j) 0 := by
  obtain ⟨s,A,hb,he⟩ := h.boundary_build
  obtain ⟨hu,hi,_⟩ := RowLaw.topIn_spec ht
  rw [he] at hu
  obtain ⟨z,hz,hr⟩ := RowLaw.node_slot_of_mono hb hu
    (RowLaw.inRegion_slot_iff.mpr ⟨hi,rfl⟩) hj
  rw [← he] at hz
  refine ⟨z,hz,?_,?_⟩ <;>
    simp [← hr,Classification.stored_official (realNodes_row_one_le h.valid hz)]

theorem CopySite.slot_offset (h : CopySite p ctx c) {o : Nat}
    (hz : RowLaw.ZeroBelow (d+1) T)
    (hmiss : topIn ctx.result ctx.boundary (d+2) T = none → Cost ctx T o) (j : Nat) :
    Cost ctx (Official.slot (d+2) T j)
      (((j : Int) - heightOf (d+2) (topIn ctx.result ctx.boundary (d+2) T) + o).toNat) := by
  cases ht : topIn ctx.result ctx.boundary (d+2) T with
  | none =>
    have hc := hmiss ht
    have h0 : Cost ctx (Official.slot (d+2) T 0) o := by rwa [RowLaw.slot_zero_of_zeroBelow hz]
    have hh := h0.slots j
    rw [Nat.zero_add] at hh
    exact hh.mono (by simp only [heightOf]; omega)
  | some u =>
    let b := (official u.2.row).coeff d
    have he : heightOf (d+2) (some u) = b := rfl
    rw [he]
    rcases le_total j b with hl | hl
    · exact (h.slot ht hl).mono (Nat.zero_le _)
    have h0 := (h.slot ht (j := b) le_rfl).slots (j-b)
    rw [Nat.add_sub_of_le hl,Nat.zero_add] at h0
    exact h0.mono (by omega)

end WyPto.Cmp
#print axioms WyPto.Cmp.CopySite.slot_offset
