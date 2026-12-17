import WyPto.Total.SSBlocks
import WyPto.Mountain.CandEq

/-!
# `HypCand` from rows and left references (notes/41-lean.md §6)

Every candidate cell has value `0`, so `HypCand` follows from
* `HypCandRows`: the two copy data have the same candidate rows, and
* `HypCandLeft`: two candidates with the same row have the same left reference.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- The setting of `HypCand`, with a conclusion `Q dS dW`. -/
def CandSetting (Q : ∀ {R : Mountain} {mS mW : Array (List Ref)} {rS rW : List Ref}
    {cS cW hS hW xS xW : Nat}, ColumnCopyData R mS rS cS hS xS → ColumnCopyData R mW rW cW hW xW →
    Prop) : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (f' : List Nat) (l' : Nat),
    (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
    ∀ (_hl' : 1 < l') (p' : Preparation f' l') (j o : Nat) (R : Mountain)
      (refsS refsW : List Ref), o < f.length - p.root.column →
      DynamicBlockState p (j + 2) (p.physicalBlock hl (j + 1)) refsS
        (p.root.column + o + 1) R →
      DynamicBlockState p' (j + 1) (p.physicalBlock hl (j + 1)) refsW
        (p'.root.column + o + 1) R →
      CopyRunHistory p (j + 2) (p.physicalBlock hl (j + 1)) refsS
        (p.root.column + o + 1) R →
      CopyRunHistory p' (j + 1) (p.physicalBlock hl (j + 1)) refsW
        (p'.root.column + o + 1) R →
      ∀ (dS : ColumnCopyData R p.marked refsS (p.root.column + o + 1)
          ((j + 2) * (p.reduced.size - 1 - p.root.column)) p.root.column)
        (dW : ColumnCopyData R p'.marked refsW (p'.root.column + o + 1)
          ((j + 1) * (p'.reduced.size - 1 - p'.root.column)) p'.root.column),
        Q dS dW

/-- The candidate rows agree. -/
def HypCandRows : Prop := CandSetting (fun dS dW => ∀ γ, CandRow dW γ ↔ CandRow dS γ)

/-- Candidates with the same row have the same left reference. -/
def HypCandLeft : Prop := CandSetting (fun dS dW =>
  ∀ cW ∈ dW.candidates, ∀ cS ∈ dS.candidates, cW.row = cS.row → cW.left = cS.left)

theorem hypCand_of_rows_left (hRows : HypCandRows) (hLeft : HypCandLeft) : HypCand := by
  intro s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW dS dW
  exact candidates_iff_of dS dW
    (hRows s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW dS dW)
    (hLeft s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW dS dW)

/-- **|official ω-Y| = |weak ω-Y|** from (6.6), (Rt), the candidate rows, the left references
and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_Rt_rows_left_TR (h66 : Hyp66pos) (hRt : HypRt)
    (hRows : HypCandRows) (hLeft : HypCandLeft) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_Rt_cand_TR h66 hRt (hypCand_of_rows_left hRows hLeft) htr

end WyPto.Chain

#print axioms WyPto.Chain.hypCand_of_rows_left
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_Rt_rows_left_TR
