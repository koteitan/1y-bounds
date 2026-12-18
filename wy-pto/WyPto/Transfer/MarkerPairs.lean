import WyPto.Transfer.EmitPairs
import WyPto.Transfer.RouteTotals

/-!
# From numerical marker output on actual weak blocks to order type equality
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official WyPto.Chain
open OmegaY.Expansion (Preparation ColumnCopyData)
open OmegaY.Expansion.Dynamics (Expr)

/-- Test only actual columns of completed weak expansions. -/
def HypRmkPairs : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v →
    ∀ (f : List Nat) (l : Nat), v.val = f ++ [l] → ∀ (hl : 1 < l)
      (p : Preparation f l) (m : Nat), 0 < m →
    let A := p.spliceMountain hl m
    ∀ X, f.length < X → ∀ c : Column, A[X]? = some c →
    let ctx := ctxAt p.initial p.root.column f.length (A.extract 0 X) X
    ∃ es, emitsO mkOracles ctx (official p.lastTop.row) = .ok es ∧ Matches ctx es c

theorem hypRmkCells_of_pairs (h : HypRmkPairs) : HypRmkCells := by
  intro v hv M Mr R col rc t root marked hM hcol ht hr hτ _ hrc hMr hm hW X hX hX0 refs xs href hw
  obtain ⟨f, l, he, hl, p, hi, hp, htop, hmk, hlen⟩ := prepare_of_top hM hcol ht hr hτ hMr hm
  obtain ⟨out, hb, hpre⟩ := hW.realise hM hcol ht hr hrc hMr hm he hl p
  let A := p.spliceMountain hl (R.size+1)
  have hA : A[X]? = some R[X] := hpre.column_read (Array.getElem?_eq_getElem hX)
  have hex : R.extract 0 X = A.extract 0 X := extract_eq_of_getElem? hX.le
    (hX.le.trans hpre.size_le) (fun i hi => (hpre i (hi.trans hX)).symm)
  rw [hlen] at hX0
  obtain ⟨d, ⟨data⟩⟩ := localCopy_with_data p hl hX0 (fun _ _ => rfl) hA
  have hbs : weakBoundaries t root rc = p.boundaries := by
    rw [← htop, ← hp, p.boundaries_of_column (rootColumn := rc) (by rw [hi, hp]; exact hrc)]
    rfl
  rw [hbs, ← hp, hlen, hex] at href
  rw [hex, ← hmk, ← hp, hlen, local_refs d href,
      Nat.mul_comm (f.length-p.root.column), local_block d,
      show X - d.shift = d.j by have := d.dest; omega] at hw
  have hperm := weakCells_perm data hw d.run
  rw [hlen, ← hp, ← htop, hex, ← hi]
  obtain ⟨es, hem, hmatch⟩ := h v hv f l he hl p (R.size+1) (by omega) X hX0 _ hA
  obtain ⟨hne, hsort, hcells, hblank⟩ := hmatch.cells hb hA (by omega) rfl
  rw [hblank] at hperm
  exact ⟨es, _, hem, hne, hsort, hcells, hperm⟩

end WyPto.Cmp

namespace WyPto.Chain

open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Cmp

theorem official_of_weak_of_pairs_totals (hp : HypRmkPairs) (ht : HypRouteTotals)
    {v : Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) : WyPto.Dyn.Generated v :=
  official_of_weak_of_cells_totals (hypRmkCells_of_pairs hp) ht hv

theorem omegaType_eq_weak_of_pairs_totals (hp : HypRmkPairs) (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_totals (hypRmkCells_of_pairs hp) ht

end WyPto.Chain

#print axioms WyPto.Cmp.hypRmkCells_of_pairs
#print axioms WyPto.Chain.omegaType_eq_weak_of_pairs_totals
