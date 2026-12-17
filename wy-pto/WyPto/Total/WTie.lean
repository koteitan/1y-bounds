import WyPto.Total.WEqSource

/-!
# The first equality of column `L` of `D₁` (13-tie (TIE), the form used for 06-k1 Lemma 5.1)

`HypEqD1` asks for the whole equality pattern of column `L` of `D₁ = physicalBlock 1` and for the
highest-row condition. With the source pattern of `WEqSource.lean`, it is enough to know where
the *first* equality of column `L` lands: at `q = (x₀, k)`, the node of column `x₀` that the
source pattern names (the image `ψ(ρ*)` of the root), with `B(row u, row q) = τ`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- The search at threshold `v + 1` from node `i` of column `L` meets the value `v`. -/
def EqAt (D : Mountain) (L i : Nat) (c : Cell) : Prop :=
  ∃ (r : Ref) (rc : Cell), findParentAux D (c.value + 1) L ⟨L, i⟩ = .ok r ∧
    cellAt D r = .ok rc ∧ rc.value = c.value

/-- **(TIE) at column `L` of `D₁`.** Some node of column `L` has an equality, and the first one
lands at the node `(x₀, k)` of the source pattern, with `B(row u, row q) = τ`. -/
def HypTieD1 : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (nodesX : Column) (ks : Nat),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∃ nodes : Column,
      (p.physicalBlock hl 1)[f.length + (f.length - p.root.column)]? = some nodes ∧
      (∃ (i : Nat) (c : Cell), 1 ≤ i ∧ nodes[i]? = some c ∧
        EqAt (p.physicalBlock hl 1) (f.length + (f.length - p.root.column)) i c) ∧
      ∀ (i : Nat) (c : Cell), 1 ≤ i → nodes[i]? = some c →
        (∀ (j : Nat) (c' : Cell), 1 ≤ j → j < i → nodes[j]? = some c' →
          ¬ EqAt (p.physicalBlock hl 1) (f.length + (f.length - p.root.column)) j c') →
        ∀ (r : Ref) (rc : Cell),
          findParentAux (p.physicalBlock hl 1) (c.value + 1)
            (f.length + (f.length - p.root.column))
            ⟨f.length + (f.length - p.root.column), i⟩ = .ok r →
          cellAt (p.physicalBlock hl 1) r = .ok rc → rc.value = c.value →
          r = ⟨f.length, ks⟩ ∧ Row.B c.row rc.row = p.lastTop.row

/-- `D₁` keeps the columns of `reduced`. -/
theorem physicalBlock_one_preserves {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) :
    PreservesColumns p.reduced (p.physicalBlock hl 1) :=
  p.blocks_preserved hl (i := 0) (j := 1) (by omega) rfl (p.physicalBlock_run hl 1)

theorem hypEqD1_of_tie (h : HypTieD1) : HypEqD1 := by
  intro s f l hs hl p
  classical
  obtain ⟨nodesX, ks, hX, hks, hE, hmax⟩ := source_eqPattern_max p hl
  obtain ⟨nodes, hN, ⟨i0, c0, hi0, hc0, heq0⟩, hfirst⟩ := h s f l hs hl p nodesX ks hX hks hE
  have hex : ∃ i, 1 ≤ i ∧ ∃ c, nodes[i]? = some c ∧
      EqAt (p.physicalBlock hl 1) (f.length + (f.length - p.root.column)) i c :=
    ⟨i0, hi0, c0, hc0, heq0⟩
  obtain ⟨hk1, c, hc, r, rc, hfr, hrc, hv⟩ := Nat.find_spec hex
  have hno : ∀ (j : Nat) (c' : Cell), 1 ≤ j → j < Nat.find hex → nodes[j]? = some c' →
      ¬ EqAt (p.physicalBlock hl 1) (f.length + (f.length - p.root.column)) j c' :=
    fun j c' h1 hj hc' heq => Nat.find_min hex hj ⟨h1, c', hc', heq⟩
  obtain ⟨hr, hB⟩ := hfirst _ c hk1 hc hno r rc hfr hrc hv
  subst hr
  refine ⟨nodes, Nat.find hex, ks, rc, hN, hk1, ⟨?_, c, hc, hfr, hrc, hv, hB⟩, ?_⟩
  · intro i c' h1 hi hc' r' rc' hf' hrc' hv'
    exact hno i c' h1 hi hc' ⟨r', rc', hf', hrc', hv'⟩
  · intro nodesX' j c' hX' hc' hrow
    rw [p.reduced_size_eq, Nat.add_sub_cancel, hX] at hX'
    obtain rfl := Option.some.inj hX'
    have hjk := hmax j c' hc' hrow
    have hlt : f.length < p.reduced.size := by rw [p.reduced_size_eq]; omega
    have hcell : cellAt p.reduced ⟨f.length, ks⟩ = .ok rc := by
      rw [← hrc]
      exact cellAt_eq_of_column_eq (physicalBlock_one_preserves p hl f.length hlt).symm
    obtain ⟨col, hcol, hks'⟩ := cellAt_ok_iff.mp hcell
    simp only at hcol hks'
    rw [hX] at hcol
    obtain rfl := Option.some.inj hcol
    have hv := ColumnCopyData.column_valid_of (build_valid_of_success p.reduced_build) hX
    rcases Nat.lt_or_eq_of_le hjk with hlt' | heq
    · exact le_of_lt (hv.rows_strict _ _ _ _ hc' hks' hlt')
    · subst heq
      rw [hc'] at hks'
      rw [Option.some.inj hks']

theorem omegaType_eq_weak_of_66pos_tie_TR (h66 : Hyp66pos) (hT : HypTieD1) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_eq_TR h66 (hypEqD1_of_tie hT) htr

end WyPto.Chain

#print axioms WyPto.Chain.physicalBlock_one_preserves
#print axioms WyPto.Chain.hypEqD1_of_tie
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_tie_TR
