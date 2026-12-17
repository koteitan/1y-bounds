import WyPto.Tie.TieMarker
import WyPto.Tie.TopCandidate

/-!
# The case `v(m) = 1` of (TIE): only the landing is left

Let the source pattern node `m = (x₀, k_s)` have value `1` (the top of column `x₀`, no father).
Then (β) (the B row of the copy `ψ(m)`) and (γ) (no equality below `ψ(m)`) hold as in the case
`v(m) ≥ 2`:

* (γ) is `HypTieBelow`, which does not use the value of `m` (TieLow.lean, TieMarker.lean).
* (β) is `top_copy_B`. Its inputs are `C₀ ≤ row m`, which holds because the search only steps
  down along `Q` (`search_row_le`), and that `m` is not a marker, which holds because a marker
  has a father and `m` has none.

The only leaf left is `HypTieOneLand`: the copy `ψ(m)` has value `1` and its search at
threshold `2` lands at `m` itself.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

/-- The search only steps down: its result is not higher than its start. -/
theorem search_row_le {M : Mountain} (hF : (Frame.ofMountain M).Ordered) {T : Nat}
    (u : (Frame.ofMountain M).Node) {r : Ref} {rc : Cell}
    (hf : findParentAux M T u.1.val (Frame.ref u) = .ok r) (hrc : cellAt M r = .ok rc) :
    rc.row ≤ (Frame.ofMountain M).height u := by
  have h := Executable.findParentAux_toOption hF T u.1.val u
  rw [hf] at h
  cases hQ : (Frame.ofMountain M).Q u with
  | none => rw [hQ] at h; simp [Except.toOption] at h
  | some q =>
    rw [hQ] at h
    simp only [Except.toOption, Option.bind_some] at h
    cases hs : (Frame.ofMountain M).seek T u.1.val q with
    | none => rw [hs] at h; simp at h
    | some z =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hz := Frame.seek_sound hs
      have h1 := Canonical.cellAt_of_frame_node M z
      rw [← h, hrc] at h1
      have hzc : (Frame.ofMountain M).cell z = rc := (Except.ok.inj h1).symm
      have h2 := hz.height_le hF
      have h3 := Frame.Q_height_le hF hQ
      have : rc.row = (Frame.ofMountain M).height z := by
        change rc.row = ((Frame.ofMountain M).cell z).row
        rw [hzc]
      rw [this]
      exact h2.trans h3

/-- A search at threshold `T'` that reaches `b`, followed by a search at a threshold
`T ≤ T'` from `b`, is one search at threshold `T`. -/
theorem hit_trans_le {F : Frame} {T T' : Nat} (hTT : T ≤ T') {q b e : F.Node}
    (h1 : Frame.Hit F T' q b) (h2 : Frame.Hit F T b e) : Frame.Hit F T q e := by
  induction h1 with
  | here _ _ => exact h2
  | next hrej hQ _ ih =>
    refine Frame.Hit.next ?_ hQ (ih h2)
    intro hh
    exact hrej ⟨hh.1, lt_of_lt_of_le hh.2 hTT⟩

/-- Along a `P` path that ends at a node of value `1`, the search at threshold `2` runs to its
end: every node before the end has a father, so its value is at least `2`. -/
theorem hit_two_of_parentPath {F : Frame} (hF : F.Ordered) {a e : F.Node}
    (path : Frame.ParentPath F a e) (he : F.value e = 1) : Frame.Hit F 2 a e := by
  induction path with
  | refl _ => exact Frame.Hit.here (by omega) (by omega)
  | cons hP _ ih =>
    obtain ⟨q, hQ, hHit⟩ := (Frame.P_iff hF).mp hP
    have hv := Frame.P_value hF hP
    refine Frame.Hit.next (by omega) hQ ?_
    exact hit_trans_le (by omega) hHit (ih he)

/-- **The threshold-`2` search from `u`.** If `Q(u) = a` and the `P` path from `a` ends at a
node `e` of value `1`, the search from `u` at threshold `2` lands at `e`. -/
theorem search_two_of_path {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u a e : (Frame.ofMountain M).Node} (hQ : (Frame.ofMountain M).Q u = some a)
    (path : Frame.ParentPath (Frame.ofMountain M) a e) (he : (Frame.ofMountain M).value e = 1) :
    findParentAux M 2 u.1.val (Frame.ref u) = .ok (Frame.ref e) := by
  have hHit := hit_two_of_parentPath hF path he
  have hrun := hHit.run hF u.1.val (Frame.Q_column_lt hF hQ)
  have h := Executable.findParentAux_toOption hF 2 u.1.val u
  rw [hQ] at h
  simp only [Option.bind_some, hrun, Option.map_some] at h
  cases hx : findParentAux M 2 u.1.val (Frame.ref u) with
  | error err => rw [hx] at h; simp [Except.toOption] at h
  | ok x => rw [hx] at h; simp only [Except.toOption, Option.some.injEq] at h; rw [h]

/-- **The source side for `v(m) = 1`.** The search from `u` at threshold `2` that lands at a
node of value `1` runs along the `P` path from `Q(u)`. -/
theorem source_two_path {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    (u : (Frame.ofMountain M).Node) (hu : Frame.Real u) {r : Ref}
    (hf : findParentAux M 2 u.1.val (Frame.ref u) = .ok r) :
    ∃ q z : (Frame.ofMountain M).Node, (Frame.ofMountain M).Q u = some q ∧
      Frame.ParentPath (Frame.ofMountain M) q z ∧ Frame.ref z = r ∧
      (Frame.ofMountain M).value z = 1 := by
  have h := Executable.findParentAux_toOption hF 2 u.1.val u
  rw [hf] at h
  cases hQ : (Frame.ofMountain M).Q u with
  | none => rw [hQ] at h; simp [Except.toOption] at h
  | some q =>
    rw [hQ] at h
    simp only [Except.toOption, Option.bind_some] at h
    cases hs : (Frame.ofMountain M).seek 2 u.1.val q with
    | none => rw [hs] at h; simp at h
    | some z =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hz := Frame.seek_sound hs
      have hqpos : 0 < (Frame.ofMountain M).value q :=
        hF.real_positive q (Frame.Q_real hF hu hQ)
      have hres := hz.result
      exact ⟨q, z, rfl, hz.parentPath hF hqpos, h.symm, by omega⟩

/-- **The landing for `v(m) = 1`.** The copy `ψ(m)` in column `L` has the value of `m`, and its
search at threshold `v(m) + 1` lands at `m = (x₀, k_s)`. -/
def HypTieOneLand : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      (Frame.ofMountain (p.spliceMountain hl 2)).value node = cX.value ∧
      findParentAux (p.spliceMountain hl 2) (cX.value + 1) node.1.val (Frame.ref node) =
        .ok ⟨f.length, ks⟩

theorem hypTieOne_of_land (hLand : HypTieOneLand) : HypTieOne := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat
  have hBelowAll : HypTieBelow := hypTieBelow_of_markGap (hypTieMarkGap_of_marker hypTieMarker_holds)
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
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
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmHeight : F.height m = cX'.row := congrArg Cell.row hmCell
  -- (β)
  have hC0y : p.rootCell.row ≤ cX'.row := by
    have hf' : findParentAux p.reduced (cX'.value + 1) m.1.val (Frame.ref m) = .ok p.root := by
      rw [hmRef, hs1]
      exact hf
    have hrc : cellAt p.reduced p.root = .ok p.rootCell := p.restored_root
    have h := search_row_le hNormal.toOrdered m hf' hrc
    rw [hmHeight] at h
    exact h
  have hunm : ¬ BucketMem p.marked f.length ⟨f.length, k⟩ := by
    intro hb
    have hmReal : Frame.Real m := by
      show 0 < execution.source.2.val
      rw [hs2]
      exact hks
    have hb' : BucketMem p.marked m.1.val (Frame.ref m) := by
      rw [hs1, hmRef]
      exact hb
    obtain ⟨par, hPar, _, _⟩ := p.real_marker_parent hmReal hb'
    have h1 := Frame.P_value hNormal.toOrdered hPar
    change 0 < F.value par ∧ F.value par < F.value m at h1
    rw [hmValue] at h1
    omega
  have hyτ : cX'.row < p.lastTop.row := by rw [← hBrow]; exact Row.lt_B _ _
  have hB : Row.B (G.cell node).row cX'.row = p.lastTop.row :=
    top_copy_B hl p hX hcX hBrow hC0y hyτ hmax hunm node origin execution hs1 hs2 hRef hBlock
  have hBelow := hBelowAll f l hl p nodesX k cX' hX hks hcX hPat node origin execution hL hs1 hs2
    hRef hBlock hSC read hread (by rw [← hB]; exact Row.lt_B _ _)
  -- the landing
  obtain ⟨hNodeVal, hLand'⟩ :=
    hLand f l hl p nodesX k cX' hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock hSC
  -- assemble
  obtain ⟨colL, hcolL, hiL⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node R node)
  have hcolL' : R[L]? = some colL := by
    have : (Frame.ref node).column = L := hL
    rw [this] at hcolL
    exact hcolL
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  have hX0 : f.length < p.reduced.size := by omega
  have hrcR : cellAt R ⟨f.length, k⟩ = .ok cX' := by
    rw [cellAt_eq_of_column_eq (hPres f.length hX0)]
    exact cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩
  have hReal : Frame.Real node := Frame.real_of_value_pos hValid.toOrdered (by
    change 0 < G.value node
    rw [hNodeVal]
    have h1 : 0 < F.value m := hNormal.real_positive m (by
      show 0 < execution.source.2.val
      rw [hs2]
      exact hks)
    rw [hmValue] at h1
    exact h1)
  refine ⟨colL, node.2.val, G.cell node, cX', hcolL', hReal, hiL, ?_, hrcR, hNodeVal.symm, hB,
    hBelow colL hcolL'⟩
  have h := hLand'
  have hv' : cX'.value = G.value node := hNodeVal.symm
  rw [hv'] at h
  change findParentAux R (G.value node + 1) node.1.val (Frame.ref node) = _ at h
  have hrefn : Frame.ref node = ⟨L, node.2.val⟩ := congrArg₂ Ref.mk hL rfl
  rw [hrefn, hL] at h
  exact h

/-- **The landing for `v(m) = 1` as a path.** The copy `ψ(m)` has the value of `m`, and the
`P` path from its first candidate `Q(ψ(m))` ends at `m = (x₀, k_s)`. -/
def HypTieOnePath : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      (Frame.ofMountain (p.spliceMountain hl 2)).value node = cX.value ∧
      ∃ a e : (Frame.ofMountain (p.spliceMountain hl 2)).Node,
        (Frame.ofMountain (p.spliceMountain hl 2)).Q node = some a ∧
        Frame.ParentPath (Frame.ofMountain (p.spliceMountain hl 2)) a e ∧
        Frame.ref e = ⟨f.length, ks⟩

theorem hypTieOneLand_of_path (hP : HypTieOnePath) : HypTieOneLand := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock hSC
  obtain ⟨hVal, a, e, hQ, path, he⟩ :=
    hP f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock hSC
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  -- `v(m) = 1`
  have hm1 : 1 ≤ cX.value := by
    have hmRef : Frame.ref execution.source = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
    have h1 := Canonical.cellAt_of_frame_node p.reduced execution.source
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    have hmCell : (Frame.ofMountain p.reduced).cell execution.source = cX := (Except.ok.inj h1).symm
    have hpos := hNormal.real_positive execution.source (by
      show 0 < execution.source.2.val
      rw [hs2]
      exact hks)
    change 0 < ((Frame.ofMountain p.reduced).cell execution.source).value at hpos
    rw [hmCell] at hpos
    exact hpos
  have hv1 : cX.value = 1 := by omega
  -- the end of the path has value `1`
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  have hX0 : f.length < p.reduced.size := by omega
  have hrcR : cellAt R ⟨f.length, ks⟩ = .ok cX := by
    rw [cellAt_eq_of_column_eq (hPres f.length hX0)]
    exact cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩
  have heVal : G.value e = 1 := by
    have h1 := Canonical.cellAt_of_frame_node R e
    rw [he, hrcR] at h1
    have : G.cell e = cX := (Except.ok.inj h1).symm
    change (G.cell e).value = 1
    rw [this, hv1]
  refine ⟨hVal, ?_⟩
  rw [hv1, ← he]
  exact search_two_of_path hValid.toOrdered hQ path heVal

/-- **The boundary image of the root in the first block is the top of column `x₀`.** The root
lies below `τ`, so its endpoint is a selected reference. Its cap lies in `p.boundaries` and above
`C₀`; the other boundaries are rows of column `c_r` at or below the root, so the cap is `τ`, and the
reference is the highest node of column `x₀` below `τ`, which is the top when the top is below
`τ`. -/
theorem root_endpoint_ref {f : List Nat} {l : Nat} (p : Preparation f l)
    {start ambient : Mountain} {references : List Ref} (hStart : start = p.reduced)
    {root : (Frame.ofMountain p.reduced).Node} (hRootRef : Frame.ref root = p.root)
    (hC0 : p.rootCell.row < p.lastTop.row)
    (rootCopy : EffectiveRootEndpoint p start references root ambient)
    {nodesX : Column} (hX : p.reduced[f.length]? = some nodesX) {top : Cell}
    (hTop : nodesX[nodesX.size - 1]? = some top) (hTopRow : top.row < p.lastTop.row) :
    rootCopy.reference = ⟨f.length, nodesX.size - 1⟩ := by
  subst hStart
  let F := Frame.ofMountain p.reduced
  have hRootCell : F.cell root = p.rootCell := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced root
    rw [hRootRef, p.restored_root] at h1
    exact (Except.ok.inj h1).symm
  have hRootHeight : F.height root = p.rootCell.row := congrArg Cell.row hRootCell
  have hRed := p.reduced_size_eq
  cases rootCopy with
  | highTail c =>
    have h1 := c.source_high
    change p.lastTop.row ≤ F.height root at h1
    rw [hRootHeight] at h1
    exact absurd (lt_of_lt_of_le hC0 h1) (lt_irrefl _)
  | selected c =>
    show c.reference = _
    obtain ⟨nodes, hColumn, hRootAt⟩ := cellAt_ok_iff.mp p.initial_root
    have hCapGt : F.height root < Row.bump (F.height root) c.degree := Row.lt_bump _ _
    rcases p.boundary_member_cases hColumn c.cap_member with hCap | ⟨i, cell, hi, hcell, hrow⟩
    · have hBelow := c.start_below
      rw [hCap] at hBelow
      have hSz : p.reduced.size - 1 = f.length := by omega
      rw [hSz, below_eq_of_top hX hTop hTopRow] at hBelow
      exact (Except.ok.inj hBelow).symm
    · exfalso
      obtain ⟨hcLt, hColG⟩ := Array.getElem?_eq_some_iff.mp hColumn
      have hValidC := p.initial_valid p.root.column hcLt
      rw [hColG] at hValidC
      have hle : cell.row ≤ p.rootCell.row := by
        rcases eq_or_lt_of_le hi with he | hlt
        · rw [he] at hcell
          rw [hcell] at hRootAt
          rw [Option.some.inj hRootAt]
        · apply le_of_lt
          exact hValidC.rows_strict _ _ _ _ hcell hRootAt hlt
      have hrow' : cell.row = Row.bump p.rootCell.row c.degree := by
        rw [hrow]
        exact congrArg (fun r => Row.bump r c.degree) hRootHeight
      rw [hRootHeight, ← hrow'] at hCapGt
      exact absurd (lt_of_lt_of_le hCapGt hle) (lt_irrefl _)

/-- **The leaf for `v(m) = 1` when `Q(m)` lies right of the root column.** -/
def HypTieOneRight : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ q : (Frame.ofMountain p.reduced).Node,
        (Frame.ofMountain p.reduced).Q execution.source = some q → p.root.column < q.1.val →
      ∃ a e : (Frame.ofMountain (p.spliceMountain hl 2)).Node,
        (Frame.ofMountain (p.spliceMountain hl 2)).Q node = some a ∧
        Frame.ParentPath (Frame.ofMountain (p.spliceMountain hl 2)) a e ∧
        Frame.ref e = ⟨f.length, ks⟩

/-- The value of `ψ(m)` (`m` is a column top, so its copy is one), and the case where `Q(m)` is
the root itself: then `Q(ψ(m))` is the frontier of column `x₀` at the height of `ψ(m)`, which is
`m`, the top of column `x₀`. -/
theorem hypTieOnePath_of_right (hRight : HypTieOneRight) : HypTieOnePath := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock hSC
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmReal : Frame.Real m := by
    show 0 < execution.source.2.val
    rw [hs2]
    exact hks
  have hm1 : 1 ≤ cX'.value := by
    have h1 := hNormal.real_positive m hmReal
    change 0 < F.value m at h1
    rw [hmValue] at h1
    exact h1
  have hv1 : cX'.value = 1 := by omega
  have hTopF : F.upper m = none := by
    cases hU : F.upper m with
    | none => rfl
    | some up =>
      obtain ⟨par, hPar, _⟩ := hNormal.upper_step m up hmReal hU
      have h1 := Frame.P_value hNormal.toOrdered hPar
      change 0 < F.value par ∧ F.value par < F.value m at h1
      rw [hmValue] at h1
      omega
  -- the value of `ψ(m)`
  have hVal : G.value node = cX'.value := by
    have h1 := (execution.copy.top_of_source_top hl hTopF).2
    have hRead := Canonical.cellAt_of_frame_node R node
    rw [hRef, execution.copy.output_read] at hRead
    have h2 : G.cell node = execution.copy.read.outputCell := (Except.ok.inj hRead).symm
    change (G.cell node).value = _
    rw [h2, h1, hv1]
  refine ⟨hVal, ?_⟩
  -- the source path
  have hf' : findParentAux p.reduced 2 m.1.val (Frame.ref m) = .ok p.root := by
    have h1 := hf
    rw [hv1] at h1
    rw [hmRef, hs1]
    exact h1
  obtain ⟨q, z, hQ, path, hzr, _⟩ := source_two_path hNormal.toOrdered m hmReal hf'
  have hzc : z.1.val = p.root.column := congrArg Ref.column hzr
  rcases path.eq_or_column_lt hNormal.toOrdered with hqz | hlt
  · subst hqz
    have hUnm : m.2.val ∉ (p.marked[m.1.val]?.getD []).map Ref.index := by
      intro hmk
      obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hmk
      have hRef' : marker = Frame.ref m := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
      obtain ⟨par, hPar, _, _⟩ := p.real_marker_parent hmReal (hRef' ▸ hMarker)
      have h1 := Frame.P_value hNormal.toOrdered hPar
      change 0 < F.value par ∧ F.value par < F.value m at h1
      rw [hmValue] at h1
      omega
    obtain ⟨actualSource, actualCandidate, hASRef, _, hAQ, _, hACol, hCut, hFront⟩ :=
      execution.copy.candidate_frontier hl hValid hUnm hQ (le_of_eq hzc.symm)
    have hAS : actualSource = node := Executable.ref_injective G (hASRef.trans hRef.symm)
    subst hAS
    let mR := hPres.mapNode m
    have hmRRef : Frame.ref mR = ⟨f.length, ks⟩ := (hPres.mapNode_ref m).trans hmRef
    have hcol : mR.1 = actualCandidate.1 := Fin.ext (by
      have h1 : mR.1.val = f.length := congrArg Ref.column hmRRef
      rw [h1, hACol, hzc, hBlock]
      omega)
    have hmRFront : Frame.frontierAt hValid.toOrdered execution.copy.read.outputCell.row hCut mR.1 =
        mR := by
      apply Frame.frontierAt_eq_of_upper_barrier hValid.toOrdered hCut
      · rw [hPres.mapNode_height]
        exact execution.copy.read.source_row_le_output
      · intro up hU
        rw [hPres.mapNode_upper_eq, hTopF] at hU
        simp at hU
    rw [hcol, hFront] at hmRFront
    exact ⟨actualCandidate, actualCandidate, hAQ, .refl _, by rw [hmRFront]; exact hmRRef⟩
  · exact hRight f l hl p nodesX ks cX' hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef
      hBlock hSC q hQ (by rw [← hzc]; exact hlt)


/-- **(U) leaf: the candidate of `ψ(m)` is the effective copy of an unmarked `q = Q(m)`.** -/
def HypTieOneQU : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ q : (Frame.ofMountain p.reduced).Node,
        (Frame.ofMountain p.reduced).Q execution.source = some q → p.root.column < q.1.val →
      ¬ BucketMem p.marked q.1.val (Frame.ref q) →
      ∀ qCopy : EffectiveCopyOccurrence p origin.block origin.start origin.references q
        (p.spliceMountain hl 2),
      ∃ a : (Frame.ofMountain (p.spliceMountain hl 2)).Node,
        (Frame.ofMountain (p.spliceMountain hl 2)).Q node = some a ∧
        Frame.ref a = qCopy.outputRef

/-- **(M) leaf: the case of a marked `q = Q(m)`.** -/
def HypTieOneMk : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ q : (Frame.ofMountain p.reduced).Node,
        (Frame.ofMountain p.reduced).Q execution.source = some q → p.root.column < q.1.val →
      BucketMem p.marked q.1.val (Frame.ref q) →
      ∃ a e : (Frame.ofMountain (p.spliceMountain hl 2)).Node,
        (Frame.ofMountain (p.spliceMountain hl 2)).Q node = some a ∧
        Frame.ParentPath (Frame.ofMountain (p.spliceMountain hl 2)) a e ∧
        Frame.ref e = ⟨f.length, ks⟩

/-- **(U) assembled.** For an unmarked `q`, the effective copy of `q` has a recorded path to the
root endpoint (Phyrion's `recorded_effective_path_to_root_exists`), which is `m`
(`root_endpoint_ref`); in the final mountain the raw path is a `P` path. -/
theorem hypTieOneRight_of (hU : HypTieOneQU) (hM : HypTieOneMk) : HypTieOneRight := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
    hSC q hQ hqRight
  by_cases hqm : BucketMem p.marked q.1.val (Frame.ref q)
  · exact hM f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
      hSC q hQ hqRight hqm
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmHeight : F.height m = cX'.row := congrArg Cell.row hmCell
  have hmReal : Frame.Real m := by
    show 0 < execution.source.2.val
    rw [hs2]
    exact hks
  have hm1 : 1 ≤ cX'.value := by
    have h1 := hNormal.real_positive m hmReal
    change 0 < F.value m at h1
    rw [hmValue] at h1
    exact h1
  have hv1 : cX'.value = 1 := by omega
  have hTopF : F.upper m = none := by
    cases hU' : F.upper m with
    | none => rfl
    | some up =>
      obtain ⟨par, hPar, _⟩ := hNormal.upper_step m up hmReal hU'
      have h1 := Frame.P_value hNormal.toOrdered hPar
      change 0 < F.value par ∧ F.value par < F.value m at h1
      rw [hmValue] at h1
      omega
  -- `m` is the top of column `x₀`
  have hksTop : ks = nodesX.size - 1 := by
    have hlt : ks < nodesX.size := (Array.getElem?_eq_some_iff.mp hcX).1
    have hlen : F.length m.1 = nodesX.size := by
      change p.reduced[m.1.val].size = nodesX.size
      have hXg : p.reduced[f.length]'(by omega) = nodesX := (Array.getElem?_eq_some_iff.mp hX).2
      have hcol : m.1.val = f.length := hs1
      simp only [hcol, hXg]
    have hnot : ¬ (m.2.val + 1 < F.length m.1) := by
      intro h
      unfold Frame.upper at hTopF
      rw [dif_pos h] at hTopF
      cases hTopF
    have h2 : m.2.val = ks := hs2
    omega
  -- the source path
  have hf' : findParentAux p.reduced 2 m.1.val (Frame.ref m) = .ok p.root := by
    have h1 := hf
    rw [hv1] at h1
    rw [hmRef, hs1]
    exact h1
  obtain ⟨q', z, hQ', path, hzr, _⟩ := source_two_path hNormal.toOrdered m hmReal hf'
  have hqq : q' = q := Option.some.inj (hQ'.symm.trans hQ)
  subst hqq
  have hzc : z.1.val = p.root.column := congrArg Ref.column hzr
  have hC0y : p.rootCell.row ≤ cX'.row := by
    have hrc : cellAt p.reduced p.root = .ok p.rootCell := p.restored_root
    have h := search_row_le hNormal.toOrdered m hf' hrc
    rw [hmHeight] at h
    exact h
  have hyτ : cX'.row < p.lastTop.row := by rw [← hBrow]; exact Row.lt_B _ _
  -- the effective copy of `q` and its path to the root endpoint
  have hBefore : q'.1.val < origin.sourceColumn + 1 := by
    have h1 := Frame.Q_column_lt hNormal.toOrdered hQ
    have h2 : m.1.val = f.length := hs1
    omega
  obtain ⟨qCopyA⟩ := origin.after_state.prior_effective_occurrence origin.after_history hl hqRight
    hBefore
  obtain ⟨rootCopy, hRaw⟩ := origin.after_state.recorded_effective_path_to_root_exists
    origin.after_history hl origin.start_run path hzc hqRight hBefore qCopyA
  have hStart : origin.start = p.reduced := by
    have h := origin.start_run
    rw [hBlock] at h
    simp only [Nat.sub_self, List.range_zero, List.forIn_nil] at h
    exact (Except.ok.inj h).symm
  have hE : rootCopy.reference = ⟨f.length, nodesX.size - 1⟩ :=
    root_endpoint_ref p hStart hzr (lt_of_le_of_lt hC0y hyτ) rootCopy hX
      (by rw [← hksTop]; exact hcX) (by exact hyτ)
  obtain ⟨a, hQa, haRef⟩ :=
    hU f l hl p nodesX ks cX' hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
      hSC q' hQ hqRight hqm (qCopyA.extend origin.preserved)
  have hRawR := hRaw.preserve origin.preserved
  let mR := hPres.mapNode m
  have hmRRef : Frame.ref mR = ⟨f.length, ks⟩ := (hPres.mapNode_ref m).trans hmRef
  have hNodeReal : Frame.Real node := by
    have hpos : 0 < G.value node := by
      have h1 := (execution.copy.top_of_source_top hl hTopF).2
      have hRead := Canonical.cellAt_of_frame_node R node
      rw [hRef, execution.copy.output_read] at hRead
      have h2 : G.cell node = execution.copy.read.outputCell := (Except.ok.inj hRead).symm
      change 0 < (G.cell node).value
      rw [h2, h1]
      decide
    exact Frame.real_of_value_pos hValid.toOrdered hpos
  have haReal : Frame.Real a := Frame.Q_real hValid.toOrdered hNodeReal hQa
  have hpath : Frame.ParentPath G a mR :=
    RawRefPath.toParentPath hValid.toOrdered (bound := R.size)
      (fun nd _ hr => expandDiagram_rawParent_eq_P hLegal hRun hr) hRawR haRef
      (by rw [hmRRef, hE, ← hksTop]) haReal a.1.isLt
  exact ⟨a, mR, hQa, hpath, hmRRef⟩


/-- **(U) leaf: the copy `ψ(m)` is raised when `q = Q(m)` is not a marker.** (Numerically: all
577 such cases among 11593 cases with `v(m) = 1`; with a marked `q`, `ψ(m)` is never raised.) -/
def HypTieOneRaised : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX → cX.value ≤ 1 →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ q : (Frame.ofMountain p.reduced).Node,
        (Frame.ofMountain p.reduced).Q execution.source = some q → p.root.column < q.1.val →
      ¬ BucketMem p.marked q.1.val (Frame.ref q) →
      (Frame.ofMountain p.reduced).height execution.source < execution.copy.read.outputCell.row

/-- **(U) from raising.** A raised copy of `m` takes the effective copy of `q` as its candidate
(`candidate_eq_raised_top`, Phyrion's argument without the father of `m`). -/
theorem hypTieOneQU_of_raised (hR : HypTieOneRaised) : HypTieOneQU := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
    hSC q hQ hqRight hqm qCopy
  have hRaised := hR f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2
    hRef hBlock hSC q hQ hqRight hqm
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRoot := p.root_before_last
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmReal : Frame.Real m := by
    show 0 < execution.source.2.val
    rw [hs2]
    exact hks
  have hm1 : 1 ≤ cX'.value := by
    have h1 := hNormal.real_positive m hmReal
    change 0 < F.value m at h1
    rw [hmValue] at h1
    exact h1
  have hv1 : cX'.value = 1 := by omega
  have hmRight : p.root.column < m.1.val := by
    have h : m.1.val = f.length := hs1
    omega
  have hUnm : m.2.val ∉ (p.marked[m.1.val]?.getD []).map Ref.index := by
    intro hmk
    obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hmk
    have hRef' : marker = Frame.ref m := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
    obtain ⟨par, hPar, _, _⟩ := p.real_marker_parent hmReal (hRef' ▸ hMarker)
    have h1 := Frame.P_value hNormal.toOrdered hPar
    change 0 < F.value par ∧ F.value par < F.value m at h1
    rw [hmValue] at h1
    omega
  have hqUnm : q.2.val ∉ (p.marked[q.1.val]?.getD []).map Ref.index := by
    intro hmk
    obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hmk
    have hRef' : marker = Frame.ref q := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
    exact hqm (hRef' ▸ hMarker)
  -- `q` has a father, so it has an upper
  have hf' : findParentAux p.reduced 2 m.1.val (Frame.ref m) = .ok p.root := by
    have h1 := hf
    rw [hv1] at h1
    rw [hmRef, hs1]
    exact h1
  obtain ⟨q', z, hQ', path, hzr, _⟩ := source_two_path hNormal.toOrdered m hmReal hf'
  have hqq : q' = q := Option.some.inj (hQ'.symm.trans hQ)
  subst hqq
  have hzc : z.1.val = p.root.column := congrArg Ref.column hzr
  have hqReal : Frame.Real q' := Frame.Q_real hNormal.toOrdered hmReal hQ
  have hqUpper : ∃ up, F.upper q' = some up := by
    cases path with
    | refl _ => omega
    | cons hP _ =>
      have h1 := Frame.P_value hNormal.toOrdered hP
      exact hNormal.upper_exists q' hqReal (by omega)
  obtain ⟨up, hUp⟩ := hqUpper
  obtain ⟨actualSource, actualCandidate, hASRef, hACRef, hAQ, _⟩ :=
    execution.copy.candidate_eq_raised_top hl hValid hUnm qCopy hmReal hQ hqRight hmRight hqUnm hUp
      hRaised
  have hAS : actualSource = node := Executable.ref_injective G (hASRef.trans hRef.symm)
  subst hAS
  exact ⟨actualCandidate, hAQ, hACRef⟩

/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOneLand`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_oneLand_TR (h66 : Hyp66pos) (hLand : HypTieOneLand)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_one_TR h66 (hypTieOne_of_land hLand) htr

/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOnePath`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_onePath_TR (h66 : Hyp66pos) (hP : HypTieOnePath)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_oneLand_TR h66 (hypTieOneLand_of_path hP) htr

end WyPto.Chain

#print axioms WyPto.Chain.search_row_le
#print axioms WyPto.Chain.search_two_of_path
#print axioms WyPto.Chain.source_two_path
#print axioms WyPto.Chain.hypTieOne_of_land
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_oneLand_TR
#print axioms WyPto.Chain.hypTieOneLand_of_path
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_onePath_TR

namespace WyPto.Chain
/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOneRight`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_oneRight_TR (h66 : Hyp66pos) (hR : HypTieOneRight)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_onePath_TR h66 (hypTieOnePath_of_right hR) htr
end WyPto.Chain

#print axioms WyPto.Chain.root_endpoint_ref
#print axioms WyPto.Chain.hypTieOnePath_of_right
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_oneRight_TR

namespace WyPto.Chain
/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOneQU`, `HypTieOneMk`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_oneQUMk_TR (h66 : Hyp66pos) (hU : HypTieOneQU)
    (hM : HypTieOneMk) (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_oneRight_TR h66 (hypTieOneRight_of hU hM) htr
end WyPto.Chain

#print axioms WyPto.Chain.hypTieOneRight_of
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_oneQUMk_TR

namespace WyPto.Chain
/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOneRaised`, `HypTieOneMk`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_oneRaisedMk_TR (h66 : Hyp66pos) (hR : HypTieOneRaised)
    (hM : HypTieOneMk) (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_oneQUMk_TR h66 (hypTieOneQU_of_raised hR) hM htr
end WyPto.Chain

#print axioms WyPto.Chain.hypTieOneQU_of_raised
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_oneRaisedMk_TR

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

private theorem ref_eq_of {a b : Ref} (h1 : a.column = b.column) (h2 : a.index = b.index) :
    a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

/-- **In block 1 the reference of the root row is the top of column `x₀`.** The root row's cap
is a boundary above the root row, so it is `τ`; below `τ` the highest node of column `x₀` is its
top. -/
theorem root_row_reference {f : List Nat} {l : Nat} (hl : 1 < l) (p : Preparation f l)
    {block : Nat} {start ambient : Mountain} {references : List Ref} {next : Nat}
    (s : DynamicBlockState p block start references next ambient) (hStart : start = p.reduced)
    {nodesX : Column} (hX : p.reduced[f.length]? = some nodesX) {top : Cell}
    (hTop : nodesX[nodesX.size - 1]? = some top) (hTopRow : top.row < p.lastTop.row) :
    referenceAt ambient references p.rootCell.row = .ok top.row := by
  rw [s.referenceAt_preserved]
  have hRows : RootRowsInColumn p start (start.size - 1) := s.boundary_rows
  have hValid := s.start_valid
  have hMap := s.reference_map
  subst hStart
  have hRed := p.reduced_size_eq
  obtain ⟨nodes, hColumn, hRootAt⟩ := cellAt_ok_iff.mp p.initial_root
  obtain ⟨ceiling, degree, ref, cell, hMem, hPow, _, hBelow, hRead, _, hQuery, _, _, _⟩ :=
    RootRowsInColumn.root_interval_with_boundary hRows hValid hl hColumn hRootAt le_rfl hMap
  rcases p.boundary_member_cases hColumn hMem with hCap | ⟨i, c, hi, hc, hrow⟩
  · have hSz : p.reduced.size - 1 = f.length := by omega
    rw [hCap, hSz, below_eq_of_top hX hTop hTopRow] at hBelow
    have hRef : ref = ⟨f.length, nodesX.size - 1⟩ := (Except.ok.inj hBelow).symm
    rw [hRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hTop⟩] at hRead
    have hc : top = cell := Except.ok.inj hRead
    rw [hQuery, hc]
  · exfalso
    obtain ⟨hcLt, hColG⟩ := Array.getElem?_eq_some_iff.mp hColumn
    have hValidC := p.initial_valid p.root.column hcLt
    rw [hColG] at hValidC
    have hle : c.row ≤ p.rootCell.row := by
      rcases eq_or_lt_of_le hi with he | hlt
      · rw [he] at hc
        rw [hc] at hRootAt
        rw [Option.some.inj hRootAt]
      · exact le_of_lt (hValidC.rows_strict _ _ _ _ hc hRootAt hlt)
    have hGt : p.rootCell.row < c.row := by
      rw [hrow, hPow]
      exact Row.lt_bump _ _
    exact absurd (lt_of_lt_of_le hGt hle) (lt_irrefl _)

/-- **`HypTieOneRaised` holds.** `q = Q(m)` is not a marker, so its row is above the root row
`C₀`; `m` lies in the root cone (`root_cone_child_of_candidate`), so column `x₀` has a marker `w`
at row `C₀`. It is the marker that controls `m`, its reference is the top `m` of column `x₀`
(`root_row_reference`), and the copy row is `lift(C₀, y, y) = y + (−C₀ + y) > y`. -/
theorem hypTieOneRaised_holds : HypTieOneRaised := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
    hSC q hQ hqRight hqm
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmHeight : F.height m = cX'.row := congrArg Cell.row hmCell
  have hmReal : Frame.Real m := by
    show 0 < execution.source.2.val
    rw [hs2]
    exact hks
  have hm1 : 1 ≤ cX'.value := by
    have h1 := hNormal.real_positive m hmReal
    change 0 < F.value m at h1
    rw [hmValue] at h1
    exact h1
  have hv1 : cX'.value = 1 := by omega
  have hTopF : F.upper m = none := by
    cases hU' : F.upper m with
    | none => rfl
    | some up =>
      obtain ⟨par, hPar, _⟩ := hNormal.upper_step m up hmReal hU'
      have h1 := Frame.P_value hNormal.toOrdered hPar
      change 0 < F.value par ∧ F.value par < F.value m at h1
      rw [hmValue] at h1
      omega
  have hksTop : ks = nodesX.size - 1 := by
    have hlt : ks < nodesX.size := (Array.getElem?_eq_some_iff.mp hcX).1
    have hlen : F.length m.1 = nodesX.size := by
      change p.reduced[m.1.val].size = nodesX.size
      have hXg : p.reduced[f.length]'(by omega) = nodesX := (Array.getElem?_eq_some_iff.mp hX).2
      have hcol : m.1.val = f.length := hs1
      simp only [hcol, hXg]
    have hnot : ¬ (m.2.val + 1 < F.length m.1) := by
      intro h
      unfold Frame.upper at hTopF
      rw [dif_pos h] at hTopF
      cases hTopF
    have h2 : m.2.val = ks := hs2
    omega
  have hf' : findParentAux p.reduced 2 m.1.val (Frame.ref m) = .ok p.root := by
    have h1 := hf
    rw [hv1] at h1
    rw [hmRef, hs1]
    exact h1
  obtain ⟨q', z, hQ', path, hzr, hz1⟩ := source_two_path hNormal.toOrdered m hmReal hf'
  have hqq : q' = q := Option.some.inj (hQ'.symm.trans hQ)
  subst hqq
  -- the root node `z`
  have hzCell : F.cell z = p.rootCell := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced z
    rw [hzr, p.restored_root] at h1
    exact (Except.ok.inj h1).symm
  have hzH : F.height z = p.rootCell.row := congrArg Cell.row hzCell
  have hzReal : Frame.Real z := Frame.real_of_value_pos hNormal.toOrdered (by
    change 0 < F.value z
    rw [hz1]
    decide)
  have hzCol : z.1.val = p.root.column := congrArg Ref.column hzr
  have hLocal := weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources
  have hMarkers : markers p.reduced (Frame.ref z) = .ok p.marked := by
    rw [hzr]
    exact p.markers_built
  have hmCol : m.1.val = f.length := hs1
  -- `q` is above the root row
  have hqH : p.rootCell.row < F.height q' := by
    have hle := path.height_le hNormal.toOrdered
    rw [hzH] at hle
    rcases eq_or_lt_of_le hle with he | hlt
    · exfalso
      apply hqm
      have hqReal : Frame.Real q' := Frame.Q_real hNormal.toOrdered hmReal hQ
      exact (markers_real_member_iff_parentPath hNormal hLocal hMarkers hqReal).mpr
        ⟨by omega, z, hzReal, rfl, le_rfl, path, by rw [hzH]; exact he.symm⟩
    · exact hlt
  have hqy : F.height q' ≤ F.height m := Frame.Q_height_le hNormal.toOrdered hQ
  have hC0y : p.rootCell.row < cX'.row := by
    rw [← hmHeight]
    exact lt_of_lt_of_le hqH hqy
  have hyτ : cX'.row < p.lastTop.row := by rw [← hBrow]; exact Row.lt_B _ _
  -- the root cone of `m`
  have hConeQ : Frame.RootCone F z q' := by
    obtain ⟨v, hvR, hvc, _, hvh, hvp⟩ := path.rowShadow hNormal z hzReal rfl le_rfl
    exact ⟨v, hvR, hvc, hvh, hvp⟩
  have hConeM : Frame.RootCone F z m :=
    Frame.root_cone_child_of_candidate hNormal hzReal hQ hConeQ
      (by rw [hzH, hmHeight]; exact hC0y) (by rw [hzH]; exact hqH.le)
  obtain ⟨⟨wc, wi⟩, hwReal, hwCol, hwH, hwPath⟩ := hConeM
  dsimp only at hwCol
  subst hwCol
  have hwMarked : BucketMem p.marked m.1.val (Frame.ref (⟨m.1, wi⟩ : F.Node)) :=
    (markers_real_member_iff_parentPath hNormal hLocal hMarkers hwReal).mpr
      ⟨by show z.1.val < m.1.val; omega, z, hzReal, rfl, le_rfl, hwPath, hwH⟩
  have hwHm : F.height (⟨m.1, wi⟩ : F.Node) < F.height m := by
    rw [hwH, hzH, hmHeight]
    exact hC0y
  have hwIdx : wi.val < m.2.val := (hNormal.rows_strict m.1).lt_iff_lt.mp hwHm
  -- the marker that controls `m` is `w`
  have hMk := execution.copy.read.marker_mem
  have hMkCol : execution.copy.read.marker.column = m.1.val :=
    execution.copy.data.marker_columns _ hMk
  have hge : wi.val ≤ execution.copy.read.marker.index := by
    by_contra hlt
    exact execution.copy.read.no_between wi.val (Nat.lt_of_not_ge hlt) hwIdx.le
      (List.mem_map.mpr ⟨Frame.ref (⟨m.1, wi⟩ : F.Node), hwMarked, rfl⟩)
  have hle : execution.copy.read.marker.index ≤ wi.val := by
    by_contra hgt
    have hgt' : wi.val < execution.copy.read.marker.index := Nat.lt_of_not_ge hgt
    have hMkLt : execution.copy.read.marker.index < F.length m.1 := by
      have h1 := execution.copy.read.marker_before
      have h2 : m.2.val < F.length m.1 := m.2.isLt
      change execution.copy.read.marker.index ≤ m.2.val at h1
      omega
    let u : F.Node := ⟨m.1, ⟨execution.copy.read.marker.index, hMkLt⟩⟩
    have huReal : Frame.Real u := by
      show 0 < execution.copy.read.marker.index
      omega
    have huRef : Frame.ref u = execution.copy.read.marker := ref_eq_of hMkCol.symm rfl
    have huMem : BucketMem p.marked (Frame.ref u).column (Frame.ref u) := by
      rw [huRef, hMkCol]
      exact hMk
    obtain ⟨_, ⟨lc, li⟩, _, hlowCol, hlowIdx, _, hlowH⟩ :=
      (markers_real_member_iff_parentPath hNormal hLocal hMarkers huReal).mp huMem
    dsimp only at hlowCol hlowIdx
    subst hlowCol
    have h1 : F.height (⟨z.1, li⟩ : F.Node) ≤ F.height z :=
      (hNormal.rows_strict z.1).le_iff_le.mpr hlowIdx
    have h2 : F.height (⟨m.1, wi⟩ : F.Node) < F.height u :=
      (hNormal.rows_strict m.1).lt_iff_lt.mpr hgt'
    rw [hwH, hlowH] at h2
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)
  have hMkIdx : execution.copy.read.marker.index = wi.val := le_antisymm hle hge
  -- its current row is `C₀`
  have hSources : p.reduced[m.1.val]? = some execution.copy.data.sources :=
    (execution.copy.state.base_ambient m.1.val m.1.isLt).symm.trans
      execution.copy.data.source_column
  have hCurRow : (execution.copy.data.marker_data execution.copy.read.marker
      execution.copy.read.marker_mem).current.row = p.rootCell.row := by
    have h1 := (execution.copy.data.marker_data execution.copy.read.marker
      execution.copy.read.marker_mem).current_at
    generalize (execution.copy.data.marker_data execution.copy.read.marker
      execution.copy.read.marker_mem) = md at h1 ⊢
    obtain ⟨nodes, hn, hw⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node p.reduced
      (⟨m.1, wi⟩ : F.Node))
    have hne : nodes = execution.copy.data.sources := Option.some.inj (hn.symm.trans hSources)
    rw [hne] at hw
    have key : ∀ i, i = wi.val → execution.copy.data.sources[i]? = some md.current →
        md.current = F.cell (⟨m.1, wi⟩ : F.Node) := by
      intro i hi h
      subst hi
      exact Option.some.inj (h.symm.trans hw)
    rw [key _ hMkIdx h1]
    show F.height (⟨m.1, wi⟩ : F.Node) = _
    rw [hwH, hzH]
  -- its target row is `y`
  have hStart : origin.start = p.reduced := by
    have h := origin.start_run
    rw [hBlock] at h
    simp only [Nat.sub_self, List.range_zero, List.forIn_nil] at h
    exact (Except.ok.inj h).symm
  have hTopX : nodesX[nodesX.size - 1]? = some cX' := by rw [← hksTop]; exact hcX
  have hTgt : (execution.copy.data.marker_data execution.copy.read.marker
      execution.copy.read.marker_mem).targetCell.row = cX'.row := by
    have h1 := (execution.copy.data.marker_data execution.copy.read.marker
      execution.copy.read.marker_mem).reference
    rw [hCurRow] at h1
    have h2 := root_row_reference hl p execution.copy.state hStart hX hTopX hyτ
    exact Except.ok.inj (h1.symm.trans h2)
  -- the copy row
  show F.height m < execution.copy.read.outputCell.row
  rw [execution.copy.read.output_row, hCurRow, hTgt]
  show F.height m < Row.lift p.rootCell.row cX'.row (F.cell m).row
  rw [hmCell, hmHeight]
  exact Row.lt_add_of_ne_zero _ (Row.gap_ne_zero_of_lt hC0y)

/-- **Top theorem with the leaves `Hyp66pos`, `HypTieOneMk`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_oneMk_TR (h66 : Hyp66pos) (hM : HypTieOneMk)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_oneRaisedMk_TR h66 hypTieOneRaised_holds hM htr

end WyPto.Chain

#print axioms WyPto.Chain.root_row_reference
#print axioms WyPto.Chain.hypTieOneRaised_holds
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_oneMk_TR
