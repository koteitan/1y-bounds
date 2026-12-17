import WyPto.Tie.NoEq
import OmegaY.Expansion.CopiedNodeRetarget

/-!
# The copy of a source node in the first copied block

An origin of one node of a copied column serves every node of that column (`retarget`). From it,
the effective copy of the source `(x₀, k)` in the first copied block is a node of column
`L = x₀ + (x₀ - c_r)` with an `ExecutedNodeCopy` whose source is `(x₀, k)`.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}

/-- **The copy of `(x₀, k)` in the first block.** -/
theorem top_execution (hLast : 1 < last) {copies : Nat} (hCopies : 0 < copies)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hSize : front.length + (front.length - p.root.column) < result.size)
    {nodesX : Column} (hX : p.reduced[front.length]? = some nodesX) {ks : Nat} {cell : Cell}
    (hks : nodesX[ks]? = some cell) :
    ∃ (node : (Frame.ofMountain result).Node) (origin : CopiedNodeOrigin p result node)
      (execution : ExecutedNodeCopy origin),
      node.1.val = front.length + (front.length - p.root.column) ∧
      execution.source.1.val = front.length ∧ execution.source.2.val = ks ∧
      Frame.ref node = execution.copy.outputRef ∧ origin.block = 1 ∧
      origin.sourceColumn = front.length ∧
      ∃ read : EffectiveCopyRead origin.data ks cell origin.column, read.outputIndex = node.2.val := by
  let G := Frame.ofMountain result
  let L := front.length + (front.length - p.root.column)
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  have hLen : 0 < G.length ⟨L, hSize⟩ := by
    have := (hValid L hSize).size_ge_two
    change 0 < result[L].size
    omega
  let ν0 : G.Node := ⟨⟨L, hSize⟩, ⟨0, hLen⟩⟩
  have hL0 : p.reduced.size ≤ ν0.1.val := by change p.reduced.size ≤ L; omega
  obtain ⟨O0⟩ := p.copied_node_origin hLast hCopies hRun hL0
  -- the block is the first one and the source column is `x₀`
  have hT := O0.target_column
  have hS := O0.state.size_eq
  have hR := O0.source_right
  have hB := O0.source_bound
  have hP := O0.block_pos
  change O0.before.size = L at hT
  have hBlock : O0.block = 1 := by
    by_contra hne
    have h2 : 2 ≤ O0.block := by omega
    have := Nat.mul_le_mul_right (p.reduced.size - 1 - p.root.column) h2
    omega
  have hSource : O0.sourceColumn = front.length := by
    rw [hBlock, Nat.one_mul] at hS
    omega
  have hSources : O0.data.sources = nodesX := by
    have h := O0.source_read
    have h2 : p.reduced[O0.sourceColumn]? = some nodesX := by rw [hSource]; exact hX
    exact Option.some.inj (h.symm.trans h2)
  have hSourceAt : O0.data.sources[ks]? = some cell := by rw [hSources]; exact hks
  obtain ⟨hNoPremature, hPP, hPL⟩ :=
    O0.state.column_data_parent_inputs hLast O0.source_bound O0.data
  obtain ⟨read⟩ := O0.data.effective_copy_read hPP hPL hNoPremature O0.copy_run hSourceAt
  have hColRead : result[L]? = some O0.column := O0.column_read
  have hOut : read.outputIndex < G.length ⟨L, hSize⟩ := by
    have h1 := (Array.getElem?_eq_some_iff.mp read.output_at).1
    have h2 : result[L] = O0.column := by
      have := hColRead
      rw [Array.getElem?_eq_getElem hSize] at this
      exact Option.some.inj this
    change read.outputIndex < result[L].size
    rw [h2]
    exact h1
  let ν : G.Node := ⟨⟨L, hSize⟩, ⟨read.outputIndex, hOut⟩⟩
  let O := O0.retarget ν rfl
  obtain ⟨execution, hIdx, hRefν⟩ := O.effective_execution read rfl
  refine ⟨ν, O, execution, rfl, ?_, hIdx, hRefν, hBlock, hSource, read, rfl⟩
  rw [execution.source_column]
  exact hSource

end OmegaY.Expansion

#print axioms OmegaY.Expansion.top_execution
