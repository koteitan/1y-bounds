import WyPto.Transfer.Access
import WyPto.Transfer.RootCases

/-! The first possible disagreement of linked frames. -/
namespace WyPto.Chain
open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp WyPto.Mountain
open OmegaY.Expansion.Dynamics (Expr next)
open Subdivision
variable {cr w y q : Nat} {a u : Expr}

theorem LinkedFrames.expandedParents (z : LinkedFrames cr w a u)
    (hcy : cr < y) (hy : y+1 < a.val.length) : ExpandedParents z y := by
  intro hy' ha hu m e e' _ _ q hyq hq hs ht _ E E' he he' ce ce' hc hc'
  have pos : 1 < a.val[y]+1 := by
    have := OmegaY.Official.Reconstruction.legal_pos a.property _ (List.getElem_mem ha)
    omega
  have pos' : 1 < u.val[y+w]+1 := by
    have := OmegaY.Official.Reconstruction.legal_pos u.property _ (List.getElem_mem hu)
    omega
  obtain ⟨t⟩ := exists_preparation (v := bumpAt a y hy' ha) rfl pos
  obtain ⟨t'⟩ := exists_preparation (v := bumpAt u (y+w) (by omega) hu) rfl pos'
  have ya : (a.val.take y).length = y := by rw [List.length_take,Nat.min_eq_left ha.le]
  have yu : (u.val.take (y+w)).length = y+w := by rw [List.length_take,Nat.min_eq_left hu.le]
  have hm : 0 < m := by unfold m; omega
  obtain ⟨d⟩ := find_run (e := bumpAt a y hy' ha) rfl pos t hm (by omega) he hc
  obtain ⟨d'⟩ := find_run (e := bumpAt u (y+w) (by omega) hu) rfl pos' t' hm (by omega) he' hc'
  let o := stage z.p z.hl 0
  have hw : o.shift = w := by simp only [Stage.shift,Nat.zero_add,Nat.one_mul,z.width]
  have hA : build a.val = .ok z.p.initial := by rw [z.ha,z.p.initial_build]
  have hU : build u.val = .ok z.p'.initial := by rw [z.hu,z.p'.initial_build]
  have hf : q ≤ z.f.length := by
    rw [z.ha,List.length_append,List.length_singleton] at hq
    omega
  have source : Same z.p.reduced E q := by
    intro i hi
    exact (initial_eq_reduced_of_lt z.p z.hl (hi.trans_le hf)).symm.trans
      (prefix_columns hA he hq hs i hi)
  have prior : Same z.p'.initial o.out (q+w) := by
    intro i hi
    rw [initial_eq_reduced_of_lt z.p' z.link.last' (show i < z.f'.length by
      rw [link_width z.link,z.width]; omega),z.link.reduced]
  have target : Same o.out E' (q+w) :=
    prior.symm.trans (prefix_columns hU he' (by rw [z.length]; omega) ht)
  have bound : q ≤ cr+w := by
    have := z.p.root_before_last
    have := z.root
    have := z.width
    omega
  have eq := two_routes o z.root hw he he' source target (by rw [z.p.reduced_size_eq]; omega)
    bound (by omega) (by omega) (by omega) d d' (z.root_cases t t' hcy hy)
  have href : o.refs = z.refs := by
    have hs : BlockRefs z.p o.refs := by
      simpa only [BlockRefs,Preparation.physicalBlock_zero] using o.selected
    exact Except.ok.inj (hs.symm.trans z.map)
  have ref : ∀ row, referenceAt z.p'.initial z.refs row = referenceAt o.out z.refs row := by
    intro row
    rw [z.p.initial_referenceAt_preserved (link_preserves z.link) z.map,
      z.p.initial_referenceAt_preserved o.state.base_ambient z.map]
  have read := o.read_edges he source (B := E') (by rw [hw]; exact target) (by omega)
    (Array.getElem?_eq_some_iff.mp hc).1
  rw [hw,href] at read
  rw [← col_eq hc',parent_edges (build_valid_of_success he') (by omega)
    (Array.getElem?_eq_some_iff.mp hc').1,eq,← col_eq hc,← read]
  unfold copiedParents
  rw [gapCount_target_congr (q := q) (w := w) prior ref]

theorem hypExpandedParents_holds : HypExpandedParents := by
  intro z _ _ _ f l _ _ p w k y hlo hhi b
  have := p.root_before_last
  have := b.root
  have := b.width
  have := b.p.root_before_last
  apply b.expandedParents
  · dsimp [w] at *
    omega
  · rw [b.ha,List.length_append,List.length_singleton]
    dsimp [w] at *
    omega

theorem hypTRw_holds : HypTRw := hypTRw_of_expanded hypExpandedParents_holds

end WyPto.Chain

#print axioms WyPto.Chain.hypExpandedParents_holds
#print axioms WyPto.Chain.hypTRw_holds
