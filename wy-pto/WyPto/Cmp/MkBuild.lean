import WyPto.Official.Build

/-!
# The marker rule as a program (notes/10-kk.md §2, notes/12-leaves.md §5)

The official item program of `WyPto/Official/Build.lean`, with its three oracles made parameters:

* (M1) `asc`: whether the column `x` ascends in a region. The official rule follows in-row
  parents `P` from the node of column `x` at the reference row of `C = row(top_S(c_r))` to the root
  column. The marker rule asks in addition that the node `(x, C)`, if it exists, is a marker: its
  `P`-path reaches the root column (notes/08-kk.md §2, table).
* (M2) `cleanLeft`: the left column of a level-1 node copied from a clean row `C` in a gap stage
  above the root stage (an item `({C}, {θ}, C, o, 1)`). The official rule takes `col π(x, C)`
  (the stored left endpoint); the marker rule takes `col P(x, C)` (the in-row parent). Below and
  at the root stage both take `col π(x, C)`.
* (M3) `gens`: the number of generations of case 4. The official rule counts steps of stored left
  endpoints along row `C`; the marker rule counts steps of in-row parents.

`expandDiagramO offOracles` is the official program (`expandDiagramO_off`, by `rfl`);
`expandDiagramO mkOracles` is the marker rule.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official

/-- The three oracles of the item program. -/
structure Oracles where
  asc : Context → Option (Ref × Cell) → Result Bool
  cleanLeft : Context → Item → Ref → Cell → Result Nat
  gens : Context → Row → Ref → Cell → Result Nat

/-- The children of an item of level `d ≥ 2`, with the oracles as parameters (a copy of
`Official.childItems`). -/
def childItemsO (O : Oracles) (ctx : Context) (d : Nat) (it : Item) : Result (List Item) := do
  let M := ctx.source
  let x := ctx.x
  let i := ctx.block
  match topIn M x d it.source with
  | none => return []
  | some (_, aCell) =>
    let hTop := height d (official aCell.row)
    let hCut := heightOf d (topIn M ctx.lastColumn d it.source)
    let rho := topIn M ctx.rootColumn d it.source
    let hRoot := heightOf d rho
    let rhoRow := match rho with | none => (0 : Row) | some (_, c) => official c.row
    let sl := slot d it.source
    let tl := slot d it.target
    let e := if d = 2 then 1 else 0
    let asc ← O.asc ctx rho
    if ¬ asc then
      -- case 1
      if it.clean.isSome ∨ it.offset ≠ 0 ∨ it.cutBottom then throw .cleanCopyNotAscending
      return (List.range (hTop + 1)).map fun (j : Nat) => ⟨sl j, tl j, none, 0, false⟩
    match it.clean with
    | none =>
      if ¬ it.cutBottom then
        -- case 2
        let lift : Int := ((hCut : Int) - hRoot) * i
        return (List.range (((hTop : Int) + lift + 1).toNat)).map fun (j : Nat) =>
          if j < hRoot then ⟨sl j, tl j, none, 0, false⟩
          else if (j : Int) < hRoot + lift + e then ⟨sl hRoot, tl j, some rhoRow, 0, decide (hRoot < j)⟩
          else ⟨sl ((j : Int) - lift).toNat, tl j, none, 0, decide (i ≠ 0 ∧ (j : Int) = hRoot + lift)⟩
      else
        -- case 3
        let hB := heightOf d (topIn ctx.result ctx.boundary d it.target)
        let tgt := if i = 0 then hTop else hB + hTop
        return ((List.range (tgt + 1)).filter (hRoot ≤ ·)).map fun (j : Nat) =>
          if j < hB + hRoot + e then ⟨sl hRoot, tl (j - hRoot), some rhoRow, 0, true⟩
          else ⟨sl (j - hB), tl (j - hRoot), none, 0, decide (j = hB + hRoot)⟩
    | some C =>
      -- case 4
      let (csRef, cs) ← match nodeAt M x C with
        | none => throw .missingCleanSource
        | some p => pure p
      let g ← O.gens ctx C csRef cs
      let b := topIn ctx.result ctx.boundary d it.target
      let hB := heightOf d b
      let tgt : Int := if i = 0 then hTop else (hB : Int) + g - it.offset
      if ¬ it.cutBottom ∧ (b.isNone ∨ it.offset ≠ 0) then throw .missingBoundaryNode
      return (List.range (tgt + 1).toNat).map fun (j : Nat) =>
        let oj := ((j : Int) - hB + it.offset).toNat
        if it.cutBottom then ⟨sl hRoot, tl j, some C, oj, true⟩
        else if j < hRoot then ⟨sl j, tl j, none, 0, false⟩
        else ⟨sl hRoot, tl j, some C, oj, decide (hRoot < j)⟩

/-- A level-1 item (a copy of `Official.levelOne`). -/
def levelOneO (O : Oracles) (ctx : Context) (it : Item) : Result (List Emit) := do
  match nodeAt ctx.source ctx.x it.source with
  | none => return []
  | some (_, src) =>
    match it.clean with
    | some C =>
      match nodeAt ctx.source ctx.x C with
      | none => throw .missingCleanSource
      | some (csRef, cs) => return [⟨it.target, some (← O.cleanLeft ctx it csRef cs)⟩]
    | none =>
      if it.source = 0 then return [⟨it.target, none⟩]
      else return [⟨it.target, some (← leftColumn src)⟩]

/-- Process an item of level `d`, depth first (a copy of `Official.runItem`). -/
def runItemO (O : Oracles) (ctx : Context) : Nat → Item → Result (List Emit)
  | 0, _ => pure []
  | 1, it => levelOneO O ctx it
  | d + 2, it => do
      let children ← childItemsO O ctx (d + 2) it
      let outs ← children.mapM (runItemO O ctx (d + 1))
      return outs.flatten

/-- Copy the column `x` into block `i` (a copy of `Official.copyColumn`). -/
def copyColumnO (O : Oracles) (ctx : Context) (τ : Row) : Result Column := do
  let mut emits : List Emit := []
  for (d, it) in lowerItems τ do
    emits := emits ++ (← runItemO O ctx d it)
  let xa := if ctx.x = ctx.lastColumn then ctx.rootColumn else ctx.x
  for (_, cell) in realNodes ctx.source xa do
    if τ ≤ official cell.row then
      emits := emits ++ [⟨official cell.row, some (← leftColumn cell)⟩]
  assemble ctx emits

/-- The output mountain (a copy of `Official.expandDiagram`). -/
def expandDiagramO (O : Oracles) (values : List Nat) (copies : Nat) : Result Mountain := do
  let M ← liftE ((Canonical.build values).mapError Expansion.Error.canonical)
  if values.isEmpty then return M
  let x0 := M.size - 1
  let lastCol ← liftE (Expansion.columnAt M x0)
  let t ← liftE (Expansion.top lastCol)
  let τ := official t.row
  if τ = 0 ∨ copies = 0 then return M.pop
  let root ← liftE (Expansion.leftOf t)
  let cr := root.column
  if ¬ cr < x0 then throw (.expansion .invalidRoot)
  let w := x0 - cr
  let mut R := M.extract 0 x0
  for i in List.range (copies + 1) do
    for x in blockColumns cr x0 copies i do
      if R.size ≠ x + w * i then throw (.expansion .misplacedFill)
      let ctx : Context := ⟨M, R, x, i, cr, w, x0⟩
      let col ← copyColumnO O ctx τ
      R := R.push col
  return R

/-! ## The two rules -/

/-- The official oracles. -/
def offOracles : Oracles where
  asc := ascends
  cleanLeft := fun _ _ _ cs => leftColumn cs
  gens := fun ctx C r c => generations ctx.source ctx.rootColumn C (ctx.x + 1) r c 0

/-- (M1) The official test, and in addition: the node `(x, C)`, if it exists, reaches the root
column by in-row parents (it is a marker). -/
def mkAscends (ctx : Context) (rho : Option (Ref × Cell)) : Result Bool := do
  if ¬ (← ascends ctx rho) then return false
  match rho with
  | none => pure false
  | some (_, rc) =>
      match nodeAt ctx.source ctx.x (official rc.row) with
      | none => pure true
      | some (ref, _) => reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) ref

/-- (M2) The column of the in-row parent `P(x, C)`. -/
def mkCleanLeft (ctx : Context) (r : Ref) : Result Nat := do
  match ← liftE (Expansion.weakParent ctx.source r) with
  | none => throw .missingParent
  | some p => pure p.column

/-- (M3) The number of in-row parent steps from `(x, C)` until the column is at most the root
column. -/
def mkGenerations (M : Mountain) (rootColumn : Nat) : Nat → Ref → Nat → Result Nat
  | 0, _, _ => throw .searchExhausted
  | fuel + 1, ref, g =>
      if ref.column ≤ rootColumn then pure g else do
        match ← liftE (Expansion.weakParent M ref) with
        | none => throw .generationLeavesRow
        | some p => mkGenerations M rootColumn fuel p (g + 1)

/-- The marker oracles. -/
def mkOracles : Oracles where
  asc := mkAscends
  cleanLeft := fun ctx it r cs => if it.cutBottom then mkCleanLeft ctx r else leftColumn cs
  gens := fun ctx _ r _ => mkGenerations ctx.source ctx.rootColumn (ctx.x + 1) r 0

/-! ## The official program is the instance with the official oracles -/

theorem childItemsO_off : childItemsO offOracles = Official.childItems := rfl

theorem levelOneO_off : levelOneO offOracles = Official.levelOne := rfl

theorem runItemO_off (ctx : Context) : ∀ d it, runItemO offOracles ctx d it = Official.runItem ctx d it
  | 0, _ => rfl
  | 1, _ => rfl
  | d + 2, it => by
      simp only [runItemO, Official.runItem, childItemsO_off]
      congr 1
      funext children
      congr 1
      congr 1
      funext it'
      exact runItemO_off ctx (d + 1) it'

theorem copyColumnO_off : copyColumnO offOracles = Official.copyColumn := by
  funext ctx τ
  have h : runItemO offOracles ctx = Official.runItem ctx := by
    funext d it
    exact runItemO_off ctx d it
  simp only [copyColumnO, Official.copyColumn, h]

theorem expandDiagramO_off : expandDiagramO offOracles = Official.expandDiagram := by
  funext values copies
  simp only [expandDiagramO, Official.expandDiagram, copyColumnO_off]

/-- The marker rule's output mountain. -/
def mkDiagram : List Nat → Nat → Result Mountain := expandDiagramO mkOracles

end WyPto.Cmp

#eval (WyPto.Cmp.mkDiagram [1, 3, 4, 3] 2).toOption.map (·.size)
#eval (WyPto.Cmp.mkDiagram [1, 3, 4, 3] 2).toOption.map
  (fun M => M.toList.map fun c => c[1]?.map (·.value))
#eval (OmegaY.Official.expand [1, 3, 4, 3] 2).toOption
#eval (OmegaY.Expansion.expand [1, 3, 4, 3] 2).toOption
