import WyPto.Tie.TopRow
import WyPto.Tie.FillNoEq
import OmegaY.Expansion.ActualEffectiveOrder
import OmegaY.Expansion.SourceFatherBound

/-!
# (γ) for the copies of unmarked sources

In column `L` of the final expansion, a node below `ψ(m)` that is the effective copy of an
unmarked source `(x₀, i)` has `1 ≤ i < k` (order of effective copies), so its source has no
equality (the first part of `EqPattern`), and `nonmarker_noeq` carries this to the copy. What is
left of (γ) is the leaf `HypTieMarkGap`: the nodes below `ψ(m)` that are not such copies (the
copies of markers and the fill nodes, notes/13-tie.md (T2)).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open WyPto.Mountain

/-- **(γ) for marker copies and fill nodes.** -/
def HypTieMarkGap : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ (read : EffectiveCopyRead origin.data ks cX origin.column), read.outputIndex = node.2.val →
      ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row < p.lastTop.row →
      ∀ (nodes : Column),
        (p.spliceMountain hl 2)[f.length + (f.length - p.root.column)]? = some nodes →
        ∀ (j : Nat) (c : Cell), 1 ≤ j → j < node.2.val → nodes[j]? = some c →
          (¬ ∃ (sIdx : Nat) (sCell : Cell)
              (r : EffectiveCopyRead origin.data sIdx sCell origin.column),
              r.outputIndex = j ∧ sIdx ∉ origin.data.bucket.map Ref.index) →
          ¬ EqAt (p.spliceMountain hl 2) (f.length + (f.length - p.root.column)) j c

theorem hypTieBelow_of_markGap (hMG : HypTieMarkGap) : HypTieBelow := by
  intro f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef hBlock hSC
    read hread hNodeLow nodes hNodes j c hj1 hjlt hc
  by_cases hE : ∃ (sIdx : Nat) (sCell : Cell)
      (r : EffectiveCopyRead origin.data sIdx sCell origin.column),
      r.outputIndex = j ∧ sIdx ∉ origin.data.bucket.map Ref.index
  swap
  · exact hMG f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef hBlock
      hSC read hread hNodeLow nodes hNodes j c hj1 hjlt hc hE
  obtain ⟨sIdx, sCell, r, hr, hunm⟩ := hE
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hNormal : F.Normal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValidR := expandDiagram_valid_of_success hLegal hRun
  -- the sources of the copied column
  have hSources : origin.data.sources = nodesX := by
    have h2' : p.reduced[origin.sourceColumn]? = some nodesX := by rw [hSC]; exact hX
    exact Option.some.inj (origin.source_read.symm.trans h2')
  have hsAt : nodesX[sIdx]? = some sCell := by
    calc nodesX[sIdx]? = origin.data.sources[sIdx]? := by rw [hSources]
      _ = _ := r.source_at
  -- the source index is below `ks`
  have hlt : sIdx < ks := by
    rcases lt_trichotomy sIdx ks with h | h | h
    · exact h
    · exfalso
      subst h
      have hcc : sCell = cX := Option.some.inj (hsAt.symm.trans hcX)
      subst hcc
      have := (read.unique r).2.1
      omega
    · exfalso
      have := read.output_index_lt r h
      omega
  have hs1' : 1 ≤ sIdx := by
    rcases Nat.eq_zero_or_pos sIdx with h0 | h0
    · exfalso
      subst h0
      have := r.output_index_zero
      omega
    · exact h0
  -- the node of column `L` and its execution
  have hLsize : f.length + (f.length - p.root.column) < R.size :=
    (Array.getElem?_eq_some_iff.mp hNodes).1
  have hnode1 : node.1.val = f.length + (f.length - p.root.column) := hL
  have hNodesG : R[node.1.val] = nodes := by
    have := (Array.getElem?_eq_some_iff.mp hNodes).2
    simp only [hnode1]
    exact this
  have hjG : j < G.length node.1 := by
    have h1 := (Array.getElem?_eq_some_iff.mp hc).1
    change j < R[node.1.val].size
    rw [hNodesG]
    exact h1
  let u : G.Node := ⟨node.1, ⟨j, hjG⟩⟩
  have hucell : G.cell u = c := by
    change R[node.1.val][j] = c
    have h := (Array.getElem?_eq_some_iff.mp hc).2
    simp only [hNodesG]
    exact h
  let Ou := origin.retarget u rfl
  obtain ⟨ex, hexIdx, hexRef⟩ := Ou.effective_execution r hr
  have hexCol : ex.source.1.val = f.length := ex.source_column.trans hSC
  have hexRefS : Frame.ref ex.source = ⟨f.length, sIdx⟩ := congrArg₂ Ref.mk hexCol hexIdx
  have hexCell : F.cell ex.source = sCell := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced ex.source
    rw [hexRefS, cellAt_ok_iff.mpr ⟨nodesX, hX, hsAt⟩] at h1
    exact (Except.ok.inj h1).symm
  -- unmarked
  have hUnm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source) := by
    intro hb
    apply hunm
    apply List.mem_map.mpr
    refine ⟨Frame.ref ex.source, ?_, by rw [hexRefS]⟩
    change Frame.ref ex.source ∈ p.marked[origin.sourceColumn]?.getD []
    rw [hSC, ← hexCol]
    exact hb
  -- the parent of the source
  obtain ⟨wc, hwc⟩ : ∃ wc, nodesX[sIdx + 1]? = some wc := by
    have h1 := (Array.getElem?_eq_some_iff.mp hcX).1
    exact ⟨nodesX[sIdx + 1], Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hwref, _⟩ := Canonical.frame_node_of_cellAt (mountain := p.reduced)
    (ref := ⟨f.length, sIdx + 1⟩) (cellAt_ok_iff.mpr ⟨nodesX, hX, hwc⟩)
  have hUp : F.upper ex.source = some w := Frame.upper_of_refs hexRefS hwref
  have hexReal : Frame.Real ex.source := by
    show 0 < ex.source.2.val
    omega
  obtain ⟨par, hPar, _⟩ := hNormal.upper_step ex.source w hexReal hUp
  -- the copy is below `τ`
  have hLow : G.height u < p.lastTop.row := by
    have hnodeCell : nodes[node.2.val]? = some (G.cell node) := by
      obtain ⟨col, hcol, hi⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node R node)
      have : (Frame.ref node).column = f.length + (f.length - p.root.column) := hL
      rw [this, hNodes] at hcol
      obtain rfl := Option.some.inj hcol
      exact hi
    have hstrict := (hValidR _ hLsize).rows_strict j node.2.val c (G.cell node)
      (by rw [Array.getElem?_eq_getElem hLsize] at hNodes; rw [Option.some.inj hNodes]; exact hc)
      (by rw [Array.getElem?_eq_getElem hLsize] at hNodes; rw [Option.some.inj hNodes]; exact hnodeCell)
      hjlt
    change (G.cell u).row < _
    rw [hucell]
    exact hstrict.trans hNodeLow
  -- the source has no equality
  have hNo : NoEqAt p.reduced ex.source := by
    intro r' rc' hf' hrc'
    have hv : F.value ex.source = sCell.value := congrArg Cell.value hexCell
    rw [hv, hexCol, hexRefS] at hf'
    rw [hv]
    exact hPat.1 sIdx sCell hs1' hlt hsAt r' rc' hf' hrc'
  have hNoU := ex.nonmarker_noeq hl (copies := 2) (by decide) hRun hUnm hPar hLow hexRef hNo
  rintro ⟨r', rc', hf', hrc', hv'⟩
  have hvu : G.value u = c.value := congrArg Cell.value hucell
  have hrefu : Frame.ref u = ⟨f.length + (f.length - p.root.column), j⟩ := congrArg₂ Ref.mk hL rfl
  apply hNoU r' rc' (by rw [hvu, hrefu]; change findParentAux R (c.value + 1) node.1.val _ = _; rw [hL]; exact hf') hrc'
  rw [hvu]
  exact hv'

/-- **Top theorem with the leaves `HypTieMarkGap` and `HypTieOne`.** -/
theorem omegaType_eq_weak_of_66pos_markGap_TR (h66 : Hyp66pos) (hMG : HypTieMarkGap)
    (h1 : HypTieOne) (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_below_TR h66 (hypTieBelow_of_markGap hMG) h1 htr

/-- **(γ) for marker copies.** A node `(L, j)` below `ψ(m)` at the row of a marker of the
source column (Phyrion's `physicalMarker` origin) has no equality. -/
def HypTieMarker : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ (read : EffectiveCopyRead origin.data ks cX origin.column), read.outputIndex = node.2.val →
      ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row < p.lastTop.row →
      ∀ (u : (Frame.ofMountain (p.spliceMountain hl 2)).Node), u.1 = node.1 →
        1 ≤ u.2.val → u.2.val < node.2.val →
        ∀ (marker : Ref) (hm : marker ∈ origin.data.bucket),
          ((Frame.ofMountain (p.spliceMountain hl 2)).cell u).row =
            (origin.data.marker_data marker hm).current.row →
          NoEqAt (p.spliceMountain hl 2) u

theorem hypTieMarkGap_of_marker (hM : HypTieMarker) : HypTieMarkGap := by
  intro f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef hBlock hSC
    read hread hNodeLow nodes hNodes j c hj1 hjlt hc hE
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hNodesG : R[node.1.val] = nodes := by
    have := (Array.getElem?_eq_some_iff.mp hNodes).2
    simp only [hL]
    exact this
  have hjG : j < G.length node.1 := by
    have h1 := (Array.getElem?_eq_some_iff.mp hc).1
    change j < R[node.1.val].size
    rw [hNodesG]
    exact h1
  let u : G.Node := ⟨node.1, ⟨j, hjG⟩⟩
  have hucell : G.cell u = c := by
    change R[node.1.val][j] = c
    have h := (Array.getElem?_eq_some_iff.mp hc).2
    simp only [hNodesG]
    exact h
  have hNoU : NoEqAt R u := by
    let Ou := origin.retarget u rfl
    cases hO : Ou.origin with
    | effective sIdx sCell r hr _ hunm =>
      exact absurd ⟨sIdx, sCell, r, hr, hunm⟩ hE
    | physicalMarker marker hm copied _ hrow hshape =>
      exact hM f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef hBlock
        hSC read hread hNodeLow u rfl hj1 hjlt marker hm (hshape.1.symm.trans hrow)
    | referenceGap marker hm gap original hFill hMember hShape _ _ =>
      exact Ou.reference_gap_noEq hl hRun hm hFill hMember hShape
  rintro ⟨r', rc', hf', hrc', hv'⟩
  have hvu : G.value u = c.value := congrArg Cell.value hucell
  have hrefu : Frame.ref u = ⟨f.length + (f.length - p.root.column), j⟩ := congrArg₂ Ref.mk hL rfl
  apply hNoU r' rc' (by rw [hvu, hrefu]; change findParentAux R (c.value + 1) node.1.val _ = _; rw [hL]; exact hf') hrc'
  rw [hvu]
  exact hv'

/-- **Top theorem with the leaves `HypTieMarker` and `HypTieOne`.** -/
theorem omegaType_eq_weak_of_66pos_marker_TR (h66 : Hyp66pos) (hM : HypTieMarker)
    (h1 : HypTieOne) (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_markGap_TR h66 (hypTieMarkGap_of_marker hM) h1 htr

end WyPto.Chain

#print axioms WyPto.Chain.hypTieMarkGap_of_marker
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_marker_TR
#print axioms WyPto.Chain.hypTieBelow_of_markGap
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_markGap_TR
