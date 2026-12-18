import WyPto.Transfer.BucketRun

/-!
Run with `leanman check -C . checks/MarkerPairs.lean`.
Compare both programs before assembly, then check the two numerical
identities of Matches against the actual weak column.
-/

namespace WyPto.Checks.MarkerPairs

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp
open OmegaY.Official (Emit official stored)

private structure Counts where
  columns : Nat := 0
  lastSource : Nat := 0
  entries : Nat := 0
  implicitBottom : Nat := 0
  deriving Repr, BEq

private def checkWord (s : List Nat) (copies : Nat) (counts : Counts) :
    Expansion.Result Counts := do
  let M ← (build s).mapError Error.canonical
  let last := M.size-1
  let topCell ← top (← columnAt M last)
  let root ← leftOf topCell
  let reduced ← (build (reducedOf s)).mapError Error.canonical
  let marked ← markers reduced root
  let A ← expandDiagram s copies
  let τ := official topCell.row
  let mut result := counts
  for X in [last+1:A.size] do
    let ctx := ctxAt M root.column last (A.extract 0 X) X
    let .ok es := emitsO (tableOracles marked reduced root.column) ctx τ | throw .missingNode
    let .ok ms := emitsO mkOracles ctx τ | throw .missingNode
    let key := fun e : Emit => (e.row, e.leftColumn)
    unless es.map key == ms.map key do
      dbg_trace "marker output differs at s={s}, X={X}"
      throw .misplacedFill
    let c ← columnAt A X
    unless (0 :: es.map (fun e => stored e.row)) == c.toList.map Cell.row &&
        (0 :: es.map (emitCode ctx)) == parents c do
      dbg_trace "numerical comparison failed at s={s}, X={X}"
      throw .misplacedFill
    result := {
      columns := result.columns + 1
      lastSource := result.lastSource + (if ctx.x == last then 1 else 0)
      entries := result.entries + es.length
      implicitBottom := result.implicitBottom + (es.filter (·.leftColumn.isNone)).length }
  return result

private def small : List (List Nat) := do
  let a ← List.range 5
  let b ← List.range 5
  let c ← List.range 5
  let d ← List.range 4
  return [1, a+1, b+1, c+1, d+2]

private def seeds : List (List Nat) :=
  [[1,3,5], [1,4,10], [1,5,35,173], [1,3,5,7], [1,4,9,16],
   [1,4,18,90], [1,5,2,7,8,6], [1,3,6], [1,5,31,229], [1,4,25,112]]

private def extra : List (List Nat) :=
  [[1,3,6,12,9], [1,3,6,12,24,9], [1,3,6,12,24,48,9], [1,6,2,7,24,6,18,41,19,6]]

#eval show IO Unit from do
  let tests : List (List (List Nat) × Counts) :=
    [(small, ⟨2638, 1000, 11615, 1630⟩),
     (seeds, ⟨56, 20, 1079, 22⟩),
     (extra, ⟨53, 8, 386, 53⟩)]
  for (words, expected) in tests do
    let mut counts := ({} : Counts)
    for s in words do
      let .ok cs := checkWord s 3 counts | throw (IO.userError s!"check failed at {s}")
      counts := cs
    unless counts == expected do
      throw (IO.userError s!"expected {repr expected}, got {repr counts}")
    IO.println (repr counts)

end WyPto.Checks.MarkerPairs
