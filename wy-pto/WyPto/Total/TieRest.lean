import WyPto.Total.TieRes
import WyPto.Tie.ColumnOrigin

/-!
# `HypTieRes` from the B row and the lower nodes

Step (α) of notes/42-tie-lean.md: when the value of the source `m = (x₀, k)` is at least 2, the
copy `ψ(m)` of `m` in the first block is a node of column `L` whose equality search lands at `m`
(`top_execution`, `top_lands`). What is left is the B row of `ψ(m)` and the absence of equality
below `ψ(m)` (`HypTieRest`), and the case `v(m) = 1` (`HypTieOne`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- The first equality index of a column is unique. -/
theorem eqPattern_unique {D : Mountain} {L : Nat} {nodes : Column} {k k' : Nat} {q q' : Ref}
    {qc qc' : Cell} {τ τ' : Row} (h : EqPattern D L nodes k q qc τ)
    (h' : EqPattern D L nodes k' q' qc' τ') (hk : 1 ≤ k) (hk' : 1 ≤ k') : k = k' := by
  obtain ⟨hA, c, hc, hf, hqc, hv, _⟩ := h
  obtain ⟨hA', c', hc', hf', hqc', hv', _⟩ := h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd hv (hA' k c hk hlt hc q qc hf hqc)
  · exact heq
  · exact absurd hv' (hA k' c' hk' hgt hc' q' qc' hf' hqc')

/-- **(β) and (γ) at the copy of the top node.** -/
def HypTieRest : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → 2 ≤ cX.value →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ (read : EffectiveCopyRead origin.data ks cX origin.column), read.outputIndex = node.2.val →
      Row.B ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row cX.row = p.lastTop.row ∧
      ∀ (nodes : Column),
        (p.spliceMountain hl 2)[f.length + (f.length - p.root.column)]? = some nodes →
        ∀ (j : Nat) (c : Cell), 1 ≤ j → j < node.2.val → nodes[j]? = some c →
          ¬ EqAt (p.spliceMountain hl 2) (f.length + (f.length - p.root.column)) j c

/-- **The case `v(m) = 1`.** -/
def HypTieOne : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    TieResAt hl p ks

theorem hypTieRes_of_rest (hR : HypTieRest) (h1 : HypTieOne) : HypTieRes := by
  intro s f l _ hl p nodesX ks hX hks hPat
  obtain ⟨cX, hcX, hf, hqc, hv, hBrow⟩ := hPat.2
  by_cases hval : cX.value ≤ 1
  · exact h1 f l hl p nodesX ks cX hX hks hcX hval hPat
  have h2 : 2 ≤ cX.value := by omega
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  let L := f.length + (f.length - p.root.column)
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  -- maximality of `ks`
  obtain ⟨nodes', k, hX', hk, hPat', hmax⟩ := source_eqPattern_max p hl
  have hn : nodes' = nodesX := Option.some.inj (hX'.symm.trans hX)
  rw [hn] at hPat' hmax
  have hkk : k = ks := eqPattern_unique hPat' hPat hk hks
  subst hkk
  -- the copy of `m`
  have hSize : L < R.size := by
    have := p.spliceMountain_size hl 2
    unfold Splice.blockWidth at this
    change R.size = _ at this
    change L < R.size
    omega
  obtain ⟨node, origin, execution, hL, hs1, hs2, hRef, hBlock, hSC, read, hread⟩ :=
    top_execution hl (copies := 2) (by decide) hRun hSize hX hcX
  -- the source node `m`
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, k⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX.value := congrArg Cell.value hmCell
  have hmHeight : F.height m = cX.row := congrArg Cell.row hmCell
  obtain ⟨parent, hParent⟩ := hNormal.parent_exists (by rw [hmValue]; omega)
  have hf' : findParentAux p.reduced (F.value m + 1) m.1.val (Frame.ref m) = .ok p.root := by
    rw [hmValue, hmRef, hs1]
    exact hf
  have hRowLow : F.height m < p.lastTop.row := by
    rw [hmHeight, ← hBrow]
    exact Row.lt_B _ _
  have hUpperHigh : ∀ upper, F.upper m = some upper → p.lastTop.row ≤ F.height upper := by
    intro upper hU
    obtain ⟨hc1, hc2⟩ := Frame.upper_spec hU
    have hread := Canonical.cellAt_of_frame_node p.reduced upper
    obtain ⟨col, hcol, hi⟩ := cellAt_ok_iff.mp hread
    have hcolX : col = nodesX := by
      have : (Frame.ref upper).column = f.length := by
        change upper.1.val = f.length
        rw [hc1]; exact hs1
      rw [this, hX] at hcol
      exact (Option.some.inj hcol).symm
    subst hcolX
    have hidx : (Frame.ref upper).index = k + 1 := by
      change upper.2.val = k + 1
      rw [hc2]; rw [hs2]
    rw [hidx] at hi
    by_contra hlt
    have := hmax (k + 1) _ hi (lt_of_not_ge hlt)
    omega
  have hSourceColumn : m.1.val = p.reduced.size - 1 := by rw [hs1, hRed]; omega
  obtain ⟨_, hValue, hLand⟩ := execution.top_lands hl (by decide) hRun hParent hf' hqc
    (by rw [hmValue]; exact hv) hRowLow hUpperHigh hRef hBlock hSourceColumn
  obtain ⟨hB, hBelow⟩ := hR f l hl p nodesX k cX hX hks hcX h2 hPat node origin execution hL hs1
    hs2 hRef hBlock hSC read hread
  -- assemble
  obtain ⟨colL, hcolL, hiL⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node R node)
  have hcolL' : R[L]? = some colL := by
    have : (Frame.ref node).column = L := hL
    rw [this] at hcolL
    exact hcolL
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  have hX0 : f.length < p.reduced.size := by omega
  have hrcR : cellAt R ⟨f.length, k⟩ = .ok cX := by
    rw [cellAt_eq_of_column_eq (hPres f.length hX0)]
    exact cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩
  have hNodeVal : G.value node = cX.value := hValue.trans hmValue
  have hReal : Frame.Real node := Frame.real_of_value_pos hValid.toOrdered (by
    change 0 < G.value node
    rw [hNodeVal]; omega)
  refine ⟨colL, node.2.val, G.cell node, cX, hcolL', hReal, hiL, ?_, hrcR, hNodeVal.symm, hB,
    hBelow colL hcolL'⟩
  have h := hLand
  rw [hmRef] at h
  change findParentAux R (G.value node + 1) node.1.val (Frame.ref node) = _ at h
  have hrefn : Frame.ref node = ⟨L, node.2.val⟩ := congrArg₂ Ref.mk hL rfl
  rw [hrefn, hL] at h
  exact h

/-- **Top theorem with the leaves `HypTieRest` and `HypTieOne`.** -/
theorem omegaType_eq_weak_of_66pos_rest_TR (h66 : Hyp66pos) (hR : HypTieRest) (h1 : HypTieOne)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_tieRes_TR h66 (hypTieRes_of_rest hR h1) htr

end WyPto.Chain

#print axioms WyPto.Chain.eqPattern_unique
#print axioms WyPto.Chain.hypTieRes_of_rest
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_rest_TR
