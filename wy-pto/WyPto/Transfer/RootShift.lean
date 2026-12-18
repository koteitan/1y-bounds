import WyPto.Transfer.EffectiveTie

/-!
# The root of a bumped prefix in adjacent frames

The two prefix preparations read their first ties in the same
mountains as the block-copy lemmas. This identification uses only
the shared columns through the two bump positions.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry WyPto.Mountain
open OmegaY.Expansion.Dynamics (Expr)

variable {f : List Nat} {l n k : Nat} {p : Preparation f l} {R : Mountain}
    {s : (Frame.ofMountain p.reduced).Node}

/-- Every first tie strictly to the right of the frame root shifts by one block. -/
theorem firstTie_shifted (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hsize : s.1.val + (f.length - p.root.column) < R.size)
    (hk : p.root.column < k) :
    ∃ v : (Frame.ofMountain R).Node,
      v.1.val = s.1.val + (f.length - p.root.column) ∧
      FirstTie R v (k + (f.length - p.root.column)) := by
  by_cases hv : 1 < (Frame.ofMountain p.reduced).value s
  · exact firstTie_right hl hn hRun ht hr hx hsize hk hv
  have h1 := le_antisymm (le_of_not_gt hv)
    ((build_normal_of_success p.reduced_build).real_positive s ht.real)
  apply effective_firstTie hl hn hRun ht hr hx hsize (one_unmarked ht.real h1)
  intro v ov ex hb he href
  have hit := lands_one_right ex hl hRun (by rw [he]; exact ht.real) (by rw [he]; exact h1)
    href (by rw [he]; exact ht.lands) hk
  rw [hb, Nat.one_mul, p.reduced_block_width] at hit
  exact hit

variable {cr w y : Nat} {a u : Expr} (b : LinkedFrames cr w a u)
    {ha : y < a.val.length} {hu : y+w < u.val.length}
    (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))

theorem LinkedFrames.bump_ties (hy : y+1 < a.val.length) :
    let R := b.p.spliceMountain b.hl 2
    ∃ (s : (Frame.ofMountain b.p.reduced).Node) (v : (Frame.ofMountain R).Node),
      s.1.val = y ∧ FirstTie b.p.reduced s t.root.column ∧
      Row.B ((Frame.ofMountain b.p.reduced).height s) t.rootCell.row = t.lastTop.row ∧
      v.1.val = y+w ∧ FirstTie R v t'.root.column ∧
      Row.B ((Frame.ofMountain R).height v) t'.rootCell.row = t'.lastTop.row ∧
      findParentAux b.p.reduced ((Frame.ofMountain b.p.reduced).value s + 1)
        s.1.val (Frame.ref s) = .ok t.root := by
  intro R
  have hyL : y < b.f.length := by simp only [b.ha, List.length_append, List.length_singleton] at hy; omega
  have hA : build a.val = .ok b.p.initial := by rw [b.ha, b.p.initial_build]
  obtain ⟨s, hs, ht, hB, hf⟩ := firstTie_bump t hA (B := b.p.reduced)
    (fun _ hj => initial_eq_reduced_of_lt b.p b.hl (hj.trans_lt hyL))
  have hp : PreservesColumns (b.p.physicalBlock b.hl 1) R :=
    b.p.physicalBlock_preserved_next_graph b.hl 1
  have hU : build u.val = .ok b.p'.initial := by rw [b.hu, b.p'.initial_build]
  have hcols : ∀ j, j ≤ y+w → b.p'.initial[j]? = R[j]? := by
    intro j hj
    have hj' : j < b.f'.length := by rw [link_width b.link, b.width]; omega
    rw [initial_eq_reduced_of_lt b.p' b.link.last' hj', b.link.reduced]
    exact (hp j (by rw [b.p.physicalBlock_size, Splice.blockWidth, b.width]; omega)).symm
  obtain ⟨v, hv, ht', hB', _⟩ := firstTie_bump t' hU hcols
  exact ⟨s, v, hs, ht, hB, hv, ht', hB', hf⟩

include b in
/-- The moving branch of the root dichotomy, at every interior bump. -/
theorem LinkedFrames.root_shifted (hcy : cr < y) (hy : y+1 < a.val.length)
    (hk : cr < t.root.column) : t'.root.column = t.root.column + w := by
  obtain ⟨s, v, hs, ht, _, hv, ht', _⟩ := b.bump_ties t t' hy
  have hsize := v.1.isLt
  change v.1.val < (b.p.spliceMountain b.hl 2).size at hsize
  obtain ⟨z, hz, htz⟩ := firstTie_shifted b.hl (show 0 < 2 by decide)
    (b.p.expandDiagram_eq_spliceMountain b.hl (by decide)) ht
    (by rw [hs, b.root]; exact hcy) (by
      simp only [b.ha, List.length_append, List.length_singleton] at hy
      omega) (by rw [hs, b.width, ← hv]; exact hsize) (by rw [b.root]; exact hk)
  rw [hs, b.width] at hz
  rw [b.width] at htz
  exact (ht'.unique htz (hv.trans hz.symm)).2

end WyPto.Chain

#print axioms WyPto.Chain.LinkedFrames.root_shifted
