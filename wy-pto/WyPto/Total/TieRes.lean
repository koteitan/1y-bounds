import WyPto.Total.WTie

/-!
# `HypTieD1` from the final expansion with two copies

Step 6 of the assembly of `HypTieD1` (notes/42-tie-lean.md). `D₁ = physicalBlock 1` keeps its columns
in `spliceMountain 2 = expandDiagram (f ++ [l]) 2`, and the searches from column `L` (the last
column of `D₁`) read only columns `≤ L`. So `HypTieD1` follows from the same statement on the final
expansion, where the copied-node lemmas of `WyPto/Tie` apply.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- **(TIE) at column `L` of the final expansion with two copies**, for one source pattern: some
node `i₀` of column `L` lands at `(x₀, k)` with an equal value and `B(row, row) = τ`, and no node
of column `L` below it has an equality. -/
def TieResAt {f : List Nat} {l : Nat} (hl : 1 < l) (p : Preparation f l) (ks : Nat) : Prop :=
  ∃ (nodes : Column) (i₀ : Nat) (c₀ rc : Cell),
    (p.spliceMountain hl 2)[f.length + (f.length - p.root.column)]? = some nodes ∧
    1 ≤ i₀ ∧ nodes[i₀]? = some c₀ ∧
    findParentAux (p.spliceMountain hl 2) (c₀.value + 1) (f.length + (f.length - p.root.column))
      ⟨f.length + (f.length - p.root.column), i₀⟩ = .ok ⟨f.length, ks⟩ ∧
    cellAt (p.spliceMountain hl 2) ⟨f.length, ks⟩ = .ok rc ∧ rc.value = c₀.value ∧
    Row.B c₀.row rc.row = p.lastTop.row ∧
    ∀ (j : Nat) (c : Cell), 1 ≤ j → j < i₀ → nodes[j]? = some c →
      ¬ EqAt (p.spliceMountain hl 2) (f.length + (f.length - p.root.column)) j c

/-- `TieResAt` for every source pattern. -/
def HypTieRes : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (nodesX : Column) (ks : Nat),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    TieResAt hl p ks

theorem hypTieD1_of_res (h : HypTieRes) : HypTieD1 := by
  intro s f l hs hl p nodesX ks hX hks hPat
  obtain ⟨nodes, i₀, c₀, rc₀, hNodes, hi₀, hc₀, hf₀, hrc₀, hv₀, hB₀, hBelow⟩ :=
    h s f l hs hl p nodesX ks hX hks hPat
  let D := p.physicalBlock hl 1
  let R := p.spliceMountain hl 2
  let L := f.length + (f.length - p.root.column)
  have hPres : PreservesColumns D R := p.physicalBlock_preserved_next_graph hl 1
  have hSize : D.size = L + 1 := by
    have h1 := p.physicalBlock_size hl 1
    unfold Splice.blockWidth at h1
    change D.size = _ at h1
    omega
  have hLcol : R[L]? = D[L]? := hPres L (by omega)
  -- the searches from column `L` agree
  have hSearch : ∀ (T i : Nat), findParentAux D T L ⟨L, i⟩ = findParentAux R T L ⟨L, i⟩ := by
    intro T i
    apply findParentAux_eq_of_left_columns
    · exact cellAt_eq_of_column_eq hLcol.symm
    · intro c hc
      exact (hPres c (by change c < L at hc; omega)).symm
  -- cells read in `D` are read in `R`
  have hCell : ∀ (r : Ref) (rc : Cell), cellAt D r = .ok rc → cellAt R r = .ok rc := by
    intro r rc hr
    obtain ⟨col, hcol, hi⟩ := cellAt_ok_iff.mp hr
    have hlt : r.column < D.size := (Array.getElem?_eq_some_iff.mp hcol).1
    exact cellAt_ok_iff.mpr ⟨col, (hPres r.column hlt).trans hcol, hi⟩
  have hEqR : ∀ (i : Nat) (c : Cell), EqAt D L i c → EqAt R L i c := by
    intro i c ⟨r, rc, hf, hrc, hv⟩
    exact ⟨r, rc, (hSearch _ _).symm.trans hf, hCell r rc hrc, hv⟩
  have hNodesD : D[L]? = some nodes := hLcol.symm.trans hNodes
  -- the landing cell is read in `D` too
  have hX0 : f.length < D.size := by omega
  have hrcD : cellAt D ⟨f.length, ks⟩ = .ok rc₀ := by
    rw [cellAt_eq_of_column_eq (hPres f.length hX0).symm]
    exact hrc₀
  have hEq₀ : EqAt D L i₀ c₀ := ⟨⟨f.length, ks⟩, rc₀, (hSearch _ _).trans hf₀, hrcD, hv₀⟩
  refine ⟨nodes, hNodesD, ⟨i₀, c₀, hi₀, hc₀, hEq₀⟩, ?_⟩
  intro i c hi hc hFirst r rc hf hrc hv
  have hEqi : EqAt D L i c := ⟨r, rc, hf, hrc, hv⟩
  have hi_eq : i = i₀ := by
    rcases lt_trichotomy i i₀ with hlt | heq | hgt
    · exact absurd (hEqR i c hEqi) (hBelow i c hi hlt hc)
    · exact heq
    · exact absurd hEq₀ (hFirst i₀ c₀ hi₀ hgt hc₀)
  subst hi_eq
  have hcc : c = c₀ := Option.some.inj (hc.symm.trans hc₀)
  subst hcc
  have hr : r = ⟨f.length, ks⟩ := by
    have h2 := (hSearch _ _).trans hf₀
    rw [hf] at h2
    exact Except.ok.inj h2
  subst hr
  have hrc' : rc = rc₀ := Except.ok.inj (hrc.symm.trans hrcD)
  subst hrc'
  exact ⟨rfl, hB₀⟩

/-- **Top theorem with the (TIE) leaf on the final expansion.** -/
theorem omegaType_eq_weak_of_66pos_tieRes_TR (h66 : Hyp66pos) (hT : HypTieRes) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_tie_TR h66 (hypTieD1_of_res hT) htr

end WyPto.Chain

#print axioms WyPto.Chain.hypTieD1_of_res
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_tieRes_TR
