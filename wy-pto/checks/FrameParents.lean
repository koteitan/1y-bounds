import WyPto.Transfer.RouteTotals

/-!
Run with `leanman check -C . checks/FrameParents.lean` from wy-pto.
This samples the parent lists, cuts and insertion totals in both root configurations. It is outside the proof library.
-/

namespace WyPto.Checks

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp WyPto.Chain

private def bumped (a : List Nat) (y : Nat) : Expansion.Result (List Nat) := do
  let some v := a[y]? | throw .missingColumn
  return a.take y ++ [v + 1]

/-- Tabulate all cuts in one pass. Only the last two endpoints affect a gap. -/
private def cuts (g : List Endpoint → Nat) (src : Column) : Array Nat := Id.run do
  let mut out := #[0]
  let mut prev := []
  let mut n := 0
  for x in src do
    n := n + 1 + g (prev ++ [RL x])
    out := out.push n
    prev := [RL x]
  return out

private def inner (a : List Nat) (A : Mountain) (y q : Nat) :
    Expansion.Result (Ref × Nat × Column × (List Endpoint → Nat)) := do
  let T ← (build (← bumped a y)).mapError Error.canonical
  let topCell ← top (← columnAt T y)
  let r ← leftOf topCell
  let shift := blockOf r.column y q * (y-r.column)
  let j := q-shift
  let src ← columnAt A j
  let refs ← (weakBoundaries topCell r (← columnAt T r.column)).mapM
    (below A (r.column+shift))
  return (r, j, src, gapCount A A r shift j refs)

private structure Counts where
  shifted : Nat := 0
  fixed : Nat := 0
  later : Nat := 0
  gaps : Nat := 0
  right : Nat := 0
  leftLow : Nat := 0
  leftHigh : Nat := 0
  equalShifted : Nat := 0
  equalFixed : Nat := 0
  prefixes : Nat := 0
  runs : Nat := 0
  expandedRuns : Nat := 0
  eligible : Nat := 0
  deriving Repr, BEq

/-- Read the first tie directly in the unbumped column. -/
private def tieRow (A : Mountain) (y : Nat) (expected : Ref) : Expansion.Result Row := do
  let col ← columnAt A y
  for i in [1:col.size] do
    let some c := col[i]? | throw .missingColumn
    let .ok r := findParentAux A (c.value + 1) y ⟨y, i⟩ | continue
    let d ← (cellAt A r).mapError Error.canonical
    if d.value == c.value then
      unless r.column == expected.column && r.index == expected.index do throw .misplacedFill
      return c.row
  throw .misplacedFill

private def testCuts (a u : List Nat) (A U : Mountain) (r : Ref) (w y q : Nat)
    (refs : List Ref) (ce : Column) (n : Counts) : Expansion.Result Counts := do
  let (s, j, src, gf) ← inner a A y q
  let (s', j', src', gd) ← inner u U (y+w) (q+w)
  let go := gapCount A U r w q refs
  let (gv, counts) ←
    if r.column ≤ s.column && s'.column == s.column+w then do
      unless j' == j+w do throw .misplacedFill
      pure (gapCount A U r w j refs, { n with shifted := n.shifted+1 })
    else if s.column ≤ r.column && s'.column == s.column then do
      if j' ≤ y then pure ((fun _ => 0), { n with fixed := n.fixed+1 })
      else do
        let (_, j0, _, prior) ← inner a A y j'
        unless j0 == j do throw .misplacedFill
        pure (prior, { n with later := n.later+1 })
    else throw .misplacedFill
  let first := cuts gf src
  let direct := cuts gd src'
  let outer := cuts go ce
  let via := cuts gv src
  let φ := shiftParent r.column w
  let ψ := shiftParent s.column (q-j)
  let θ := shiftParent s'.column (q+w-j')
  let mut eligible := 0
  for code in (parents src).eraseDups do
    let k := if code = 0 then 0 else φ (ψ (code-1)) + 1
    let lhs := ParentScan.insertedCount (φ ∘ ψ) gv k (src.toList.map RL) +
      ParentScan.insertedCount θ gd k (src'.toList.map RL)
    let rhs := ParentScan.insertedCount (φ ∘ ψ) gf k (src.toList.map RL) +
      ParentScan.insertedCount φ go k (ce.toList.map RL)
    unless lhs == rhs do throw .misplacedFill
    if min r.column s.column < code then eligible := eligible+1
    else unless lhs == 0 do throw .misplacedFill
  unless via.back? == some src'.size && first.back? == some ce.size do throw .misplacedFill
  for i in List.range (src.size+1) do
    let some k := via[i]? | throw .misplacedFill
    let some l := first[i]? | throw .misplacedFill
    if direct[k]? != outer[l]? then throw .misplacedFill
  let codes := (parents src).toArray
  let mut start := 0
  let mut runs := 0
  let mut expanded := 0
  for i in [1:src.size+1] do
    if codes[i-1]? != codes[i]? then
      runs := runs + 1
      let some left := via[start]? >>= (fun j => direct[j]?) | throw .misplacedFill
      let some right := via[i]? >>= (fun j => direct[j]?) | throw .misplacedFill
      if right-left > i-start then expanded := expanded+1
      start := i
  let counts := { counts with
    prefixes := counts.prefixes + src.size
    runs := counts.runs + runs
    expandedRuns := counts.expandedRuns + expanded
    eligible := counts.eligible + eligible }
  let h ← tieRow A y s
  let _ ← tieRow U (y+w) s'
  let oldTop ← top (← columnAt A (a.length-1))
  if r.column < s.column then return { counts with right := counts.right+1 }
  if s.column < r.column then
    if h < oldTop.row then return { counts with leftLow := counts.leftLow+1 }
    return { counts with leftHigh := counts.leftHigh+1 }
  if s.index < r.index && s'.column != s.column then throw .misplacedFill
  if s'.column == s.column then return { counts with equalFixed := counts.equalFixed+1 }
  return { counts with equalShifted := counts.equalShifted+1 }

/-- Return the next frame and update the counts for the three routes. -/
private def testFrame (a : List Nat) (initial : Counts) : Expansion.Result (List Nat × Counts) := do
  let A ← (build a).mapError Error.canonical
  let L := a.length - 1
  let t ← top (← columnAt A L)
  let r ← leftOf t
  let w := L - r.column
  let u ← bumped (← expand a 2) (L+w)
  let U ← (build u).mapError Error.canonical
  let refs ← (weakBoundaries t r (← columnAt A r.column)).mapM (below U L)
  let mut counts := initial
  for y in List.range L do
    if y ≤ r.column then continue
    let e ← expand (← bumped a y) (a.length-y)
    if e < a then continue
    let f ← expand (← bumped u (y+w)) (a.length-y)
    if u == f.take u.length then continue
    let E ← (build e).mapError Error.canonical
    let F ← (build f).mapError Error.canonical
    let some q := (List.range a.length).find? fun q =>
      a[q]? != e[q]? || u[q+w]? != f[q+w]? | throw .missingColumn
    let ca ← columnAt A q
    let ce ← columnAt E q
    let cu ← columnAt U (q+w)
    let cf ← columnAt F (q+w)
    let okA := copiedParents A U r w q refs ca == parents cu
    let okE := copiedParents E U r w q refs ce == parents cf
    let .ok nextCounts := testCuts a u A U r w y q refs ce counts | do
      dbg_trace "cut mismatch at a={a}, y={y}, q={q}"
      throw .misplacedFill
    if !okA || !okE || q ≤ y || f < u then
      dbg_trace "a={a}, e={e}, u={u}, e'={f}, y={y}, q={q}, okA={okA}, okE={okE}"
      throw .misplacedFill
    counts := nextCounts
    if ca.size < cu.size || ce.size < cf.size then counts := { counts with gaps := counts.gaps+1 }
  return (u, counts)

private def small : List (List Nat) := do
  let a ← List.range 5
  let b ← List.range 5
  let c ← List.range 5
  let d ← List.range 4
  return [1, a+1, b+1, c+1, d+2]

private def seeds : List (List Nat) :=
  [[1,3,5], [1,4,10], [1,5,35,173], [1,3,5,7], [1,4,9,16],
   [1,4,18,90], [1,5,2,7,8,6], [1,3,6], [1,5,31,229], [1,4,25,112]]

private def batch (ss : List (List Nat)) (k : Nat) : Expansion.Result Counts := do
  let mut counts : Counts := {}
  for s in ss do
    let mut a := s
    for _ in List.range k do
      let (u, n) ← testFrame a counts
      counts := n
      a := u
  return counts

-- At y = 2 these examples extend the equality through successively
-- longer prefixes of [1,3,6,12,24,48,...]. See notes/19-bcase.md §1.
private def boundary : List (List Nat) :=
  [[1,3,6,12,9], [1,3,6,12,24,9], [1,3,6,12,24,48,9]]

#eval show IO Unit from do
  let tests : List (List (List Nat) × Nat × Counts) :=
    [(small, 1, ⟨485, 12, 0, 199, 116, 0, 12, 369, 0, 2350, 1075, 420, 571⟩),
     (seeds, 3, ⟨27, 3, 0, 30, 3, 2, 0, 24, 1, 429, 60, 27, 30⟩),
     (boundary, 1, ⟨6, 1, 2, 0, 6, 0, 3, 0, 0, 50, 18, 9, 9⟩)]
  for (ss, k, expected) in tests do
    let .ok counts := batch ss k | throw (IO.userError "frame comparison failed")
    unless counts == expected do
      throw (IO.userError s!"expected {repr expected}, got {repr counts}")
    IO.println (repr counts)

end WyPto.Checks
