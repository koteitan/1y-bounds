import WyPto.Total.SelfSim
import WyPto.Mountain.CopyCongr

/-!
# (SS) from the block step

`expandDiagram s n` is the physical block `n` of `s` with its last column removed. The reduced
mountain of `W(s)` is the physical block `1` of `s` (`stepW_reduced_columns`). So if every copy
block `j + 1` of `W(s)` equals the copy block `j + 2` of `s` on the same mountain (the physical
block `j + 1` of `s`), the physical blocks agree, and `s[n] = W(s)[n - 1]` for `n ≥ 2`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion
open OmegaY.Expansion.Dynamics (Expr)

/-- The block step (11-ss Prop. 10.23 at the level of one copy block): on the physical block
`j + 1` of `s`, the copy block `j + 1` of `W(s)` equals the copy block `j + 2` of `s`. -/
def HypBlockStep : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (f' : List Nat) (l' : Nat),
    (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
    ∀ (p' : Preparation f' l') (j : Nat),
      copyBlock (p.physicalBlock hl (j + 1)) p'.marked p'.boundaries p'.root.column
          (p'.reduced.size - 1 - p'.root.column) (j + 1) =
        copyBlock (p.physicalBlock hl (j + 1)) p.marked p.boundaries p.root.column
          (p.reduced.size - 1 - p.root.column) (j + 2)

/-- The reduced mountain of `W(s)` is the physical block `1` of `s`. -/
theorem stepW_reduced_eq_block_one (s : Expr) {f : List Nat} {l : Nat} (hs : s.val = f ++ [l])
    (hl : 1 < l) (p : Preparation f l) {f' : List Nat} {l' : Nat}
    (hW : (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'])
    (p' : Preparation f' l') : p'.reduced = p.physicalBlock hl 1 := by
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) < (Dynamics.next s 2).val.length := by
    constructor <;> omega
  have hf' : f'.length = f.length + (f.length - p.root.column) := by
    have h1 := stepW_len hL
    rw [hW] at h1
    simp at h1
    omega
  have hLoop := p.physicalBlock_run hl 2
  have hD : expandDiagram s.val 2 = .ok (p.physicalBlock hl 2).pop := by
    rw [hs]
    exact p.expandDiagram_of_blocks hl (by omega) hLoop
  have hcols := stepW_reduced_columns hL hW p' hD
  have hpres := p.physicalBlock_preserved_next_graph hl 1
  have hsize1 : (p.physicalBlock hl 1).size = f.length + (f.length - p.root.column) + 1 := by
    rw [p.physicalBlock_size hl 1]
    unfold Splice.blockWidth
    omega
  have hsize' : p'.reduced.size = f.length + (f.length - p.root.column) + 1 := by
    rw [p'.reduced_size_eq, hf']
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < f.length + (f.length - p.root.column) + 1
  · rw [hcols j hj]
    exact hpres j (by omega)
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The physical blocks of `W(s)` are those of `s`, shifted by one. -/
theorem physicalBlock_stepW (hstep : HypBlockStep) (s : Expr) {f : List Nat} {l : Nat}
    (hs : s.val = f ++ [l]) (hl : 1 < l) (p : Preparation f l) {f' : List Nat} {l' : Nat}
    (hW : (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'])
    (hl' : 1 < l') (p' : Preparation f' l') :
    ∀ j, p'.physicalBlock hl' j = p.physicalBlock hl (j + 1) := by
  intro j
  induction j with
  | zero =>
    rw [p'.physicalBlock_zero hl']
    exact stepW_reduced_eq_block_one s hs hl p hW p'
  | succ j ih =>
    obtain ⟨_, hStep', _⟩ := p'.physicalBlock_step_history hl' j
    obtain ⟨_, hStep, _⟩ := p.physicalBlock_step_history hl (j + 1)
    rw [ih, hstep s f l hs hl p f' l' hW p' j] at hStep'
    exact Except.ok.inj (hStep'.symm.trans hStep)

/-- The physical blocks of `W(s)` are those of `s`, shifted by one. -/
def HypBlocks : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (f' : List Nat) (l' : Nat),
    (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
    ∀ (hl' : 1 < l') (p' : Preparation f' l') (j : Nat),
      p'.physicalBlock hl' j = p.physicalBlock hl (j + 1)

/-- (SS) for `n ≥ 2` from the agreement of the physical blocks. -/
theorem hypSSgen_of_blocks (hblocks : HypBlocks) : HypSSgen := by
  intro s f l hs hl p n hn
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) < (Dynamics.next s 2).val.length := by
    constructor <;> omega
  obtain ⟨f', l', hW, hl'⟩ := stepW_last hL
  obtain ⟨p'⟩ := exists_preparation hW hl'
  have hb := hblocks s f l hs hl p f' l' hW hl' p' (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hb
  have hDs : expandDiagram s.val n = .ok (p.physicalBlock hl n).pop := by
    rw [hs]
    exact p.expandDiagram_of_blocks hl (by omega) (p.physicalBlock_run hl n)
  have hDW : expandDiagram (stepW s (f.length + (f.length - p.root.column))).val (n - 1) =
      .ok (p.physicalBlock hl n).pop := by
    rw [hW, ← hb]
    exact p'.expandDiagram_of_blocks hl' (by omega) (p'.physicalBlock_run hl' (n - 1))
  have hexp : expand s.val n =
      expand (stepW s (f.length + (f.length - p.root.column))).val (n - 1) := by
    unfold expand
    rw [hDs, hDW]
  apply Subtype.ext
  have h1 := Dynamics.next_run s n
  have h2 := Dynamics.next_run (stepW s (f.length + (f.length - p.root.column))) (n - 1)
  rw [hexp] at h1
  exact Except.ok.inj (h1.symm.trans h2)

/-- (SS) for `n ≥ 2` from the block step. -/
theorem hypSSgen_of_blockStep (hstep : HypBlockStep) : HypSSgen :=
  hypSSgen_of_blocks (fun s _ _ hs hl p _ _ hW hl' p' j =>
    physicalBlock_stepW hstep s hs hl p hW hl' p' j)

/-! ## The block step from single copy columns -/

/-- Two `forIn` loops over `List.range count` agree when their bodies yield the same state on
every state of an invariant that the bodies preserve. -/
theorem forIn_range'_congr {State : Type} (start count : Nat) (initial : State)
    (body₁ body₂ : Nat → State → Result (ForInStep State)) (P : Nat → State → Prop)
    (hInit : P start initial)
    (hStep : ∀ i, start ≤ i → i < start + count → ∀ state, P i state →
      ∃ next, body₁ i state = .ok (.yield next) ∧ body₂ i state = .ok (.yield next) ∧
        P (i + 1) next) :
    (forIn (List.range' start count) initial body₁ : Result State) =
      forIn (List.range' start count) initial body₂ := by
  induction count generalizing start initial with
  | zero => rfl
  | succ count ih =>
    obtain ⟨next, h₁, h₂, hNextP⟩ := hStep start le_rfl (by omega) initial hInit
    rw [List.range'_succ, List.forIn_cons, List.forIn_cons, h₁, h₂]
    exact ih (start + 1) next hNextP (fun i hLower hUpper state hState =>
      hStep i (by omega) (by omega) state hState)

theorem forIn_range_congr {State : Type} (count : Nat) (initial : State)
    (body₁ body₂ : Nat → State → Result (ForInStep State)) (P : Nat → State → Prop)
    (hInit : P 0 initial)
    (hStep : ∀ i, i < count → ∀ state, P i state →
      ∃ next, body₁ i state = .ok (.yield next) ∧ body₂ i state = .ok (.yield next) ∧
        P (i + 1) next) :
    (forIn (List.range count) initial body₁ : Result State) =
      forIn (List.range count) initial body₂ := by
  have h := forIn_range'_congr 0 count initial body₁ body₂ P hInit
    (fun i _ hi state hs => hStep i (by simpa only [Nat.zero_add] using hi) state hs)
  simpa only [← List.range_eq_range'] using h

/-- (Rt): the root column of `W(s)` is the last column `x₀ = |f|` of `s`. -/
def HypRt : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → 1 < l →
    ∀ (p : Preparation f l) (f' : List Nat) (l' : Nat),
      (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
      ∀ (p' : Preparation f' l'), p'.root.column = f.length

/-- The column step (11-ss Prop. 10.23 for one copied column): on a common state `R` of the copy
block `j + 2` of `s` and the copy block `j + 1` of `W(s)`, both started on the physical block
`j + 1` of `s`, the two runs copy the same column. -/
def HypColStep : Prop :=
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
      copyColumn R p'.marked refsW (p'.root.column + o + 1)
          ((j + 1) * (p'.reduced.size - 1 - p'.root.column)) p'.root.column =
        copyColumn R p.marked refsS (p.root.column + o + 1)
          ((j + 2) * (p.reduced.size - 1 - p.root.column)) p.root.column

/-- One block step from the column step, given that the blocks agree so far. -/
theorem copyBlock_stepW (hRt : HypRt) (hCol : HypColStep) (s : Expr) {f : List Nat} {l : Nat}
    (hs : s.val = f ++ [l]) (hl : 1 < l) (p : Preparation f l) {f' : List Nat} {l' : Nat}
    (hW : (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'])
    (hl' : 1 < l') (p' : Preparation f' l') (j : Nat)
    (hA : p'.physicalBlock hl' j = p.physicalBlock hl (j + 1)) :
    copyBlock (p.physicalBlock hl (j + 1)) p'.marked p'.boundaries p'.root.column
        (p'.reduced.size - 1 - p'.root.column) (j + 1) =
      copyBlock (p.physicalBlock hl (j + 1)) p.marked p.boundaries p.root.column
        (p.reduced.size - 1 - p.root.column) (j + 2) := by
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) < (Dynamics.next s 2).val.length := by
    constructor <;> omega
  have hf' : f'.length = f.length + (f.length - p.root.column) := by
    have h1 := stepW_len hL
    rw [hW] at h1
    simp at h1
    omega
  have hRt' := hRt s f l hs hl p f' l' hW p'
  have hwS : p.reduced.size - 1 - p.root.column = f.length - p.root.column := by
    rw [p.reduced_size_eq]; omega
  have hwW : p'.reduced.size - 1 - p'.root.column = f.length - p.root.column := by
    rw [p'.reduced_size_eq, hf', hRt']; omega
  set A := p.physicalBlock hl (j + 1) with hAdef
  have readyS : BlockReady p (j + 2) A := p.physicalBlock_ready hl (j + 1)
  have readyW : BlockReady p' (j + 1) A := hA ▸ p'.physicalBlock_ready hl' j
  obtain ⟨refsS, hMapS, initS⟩ := p.dynamic_block_init hl readyS.base_preserved readyS.valid
    readyS.size_eq readyS.boundary_rows readyS.boundary_power
  obtain ⟨refsW, hMapW, initW⟩ := p'.dynamic_block_init hl' readyW.base_preserved readyW.valid
    readyW.size_eq readyW.boundary_rows readyW.boundary_power
  have hw0 : 0 < f.length - p.root.column := by omega
  set w := f.length - p.root.column with hwdef
  let bodyS : Nat → Mountain → Result (ForInStep Mountain) := fun offset ambient => do
    let sourceColumn := p.root.column + offset + 1
    if ambient.size ≠ sourceColumn + (j + 2) * w then throw .misplacedFill
    let column ← copyColumn ambient p.marked refsS sourceColumn ((j + 2) * w) p.root.column
    return .yield (ambient.push column)
  let bodyW : Nat → Mountain → Result (ForInStep Mountain) := fun offset ambient => do
    let sourceColumn := p'.root.column + offset + 1
    if ambient.size ≠ sourceColumn + (j + 1) * w then throw .misplacedFill
    let column ← copyColumn ambient p'.marked refsW sourceColumn ((j + 1) * w) p'.root.column
    return .yield (ambient.push column)
  have hloop : (forIn (List.range w) A bodyW : Result Mountain) = forIn (List.range w) A bodyS := by
    apply forIn_range_congr _ _ _ _
      (fun o R => DynamicBlockState p (j + 2) A refsS (p.root.column + o + 1) R ∧
        DynamicBlockState p' (j + 1) A refsW (p'.root.column + o + 1) R ∧
        CopyRunHistory p (j + 2) A refsS (p.root.column + o + 1) R ∧
        CopyRunHistory p' (j + 1) A refsW (p'.root.column + o + 1) R)
      ⟨by simpa only [Nat.add_zero] using initS, by simpa only [Nat.add_zero] using initW,
        by simpa only [Nat.add_zero] using CopyRunHistory.initial p (j + 2) A refsS,
        by simpa only [Nat.add_zero] using CopyRunHistory.initial p' (j + 1) A refsW⟩
    intro o ho R ⟨stS, stW, hiS, hiW⟩
    have hNextS : p.root.column + o + 1 < p.reduced.size := by rw [p.reduced_size_eq]; omega
    have hNextW : p'.root.column + o + 1 < p'.reduced.size := by
      rw [p'.reduced_size_eq, hf', hRt']; omega
    obtain ⟨colS, hRunS, _, _, _, _, hPushS, _⟩ := stS.copy_next hl hNextS
    obtain ⟨colW, hRunW, _, _, _, _, hPushW, _⟩ := stW.copy_next hl' hNextW
    have hiS' := hiS.push stS hRunS
    have hiW' := hiW.push stW hRunW
    have hcol := hCol s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW
    rw [hwS] at hRunS
    rw [hwW] at hRunW
    rw [hwS, hwW, hRunS, hRunW] at hcol
    obtain rfl : colW = colS := Except.ok.inj hcol
    refine ⟨R.push colW, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsize := stW.size_eq
      rw [hwW] at hsize
      simp only [bodyW, hsize, ne_eq, not_true_eq_false, ↓reduceIte, hRunW]
      rfl
    · have hsize := stS.size_eq
      rw [hwS] at hsize
      simp only [bodyS, hsize, ne_eq, not_true_eq_false, ↓reduceIte, hRunS]
      rfl
    · simpa only [Nat.add_assoc] using hPushS
    · simpa only [Nat.add_assoc] using hPushW
    · simpa only [Nat.add_assoc] using hiS'
    · simpa only [Nat.add_assoc] using hiW'
  unfold copyBlock
  rw [hMapS, hMapW, hwS, hwW]
  change (forIn (List.range w) A bodyW >>= pure) = (forIn (List.range w) A bodyS >>= pure)
  rw [hloop]

/-- The physical blocks agree, from (Rt) and the column step. -/
theorem hypBlocks_of_col (hRt : HypRt) (hCol : HypColStep) : HypBlocks := by
  intro s f l hs hl p f' l' hW hl' p' j
  induction j with
  | zero =>
    rw [p'.physicalBlock_zero hl']
    exact stepW_reduced_eq_block_one s hs hl p hW p'
  | succ j ih =>
    obtain ⟨_, hStep', _⟩ := p'.physicalBlock_step_history hl' j
    obtain ⟨_, hStep, _⟩ := p.physicalBlock_step_history hl (j + 1)
    rw [ih, copyBlock_stepW hRt hCol s hs hl p hW hl' p' j ih] at hStep'
    exact Except.ok.inj (hStep'.symm.trans hStep)

/-- (SS) for `n ≥ 2` from (Rt) and the column step. -/
theorem hypSSgen_of_col (hRt : HypRt) (hCol : HypColStep) : HypSSgen :=
  hypSSgen_of_blocks (hypBlocks_of_col hRt hCol)

/-- The column step as an equality of candidate cells: on a common state `R`, every copy datum
of the `W(s)` run and of the `s` run have the same candidate cells. -/
def HypCand : Prop :=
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
        ∀ cell, cell ∈ dW.candidates ↔ cell ∈ dS.candidates

theorem hypColStep_of_cand (hRt : HypRt) (hCand : HypCand) : HypColStep := by
  intro s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) < (Dynamics.next s 2).val.length := by
    constructor <;> omega
  have hf' : f'.length = f.length + (f.length - p.root.column) := by
    have h1 := stepW_len hL
    rw [hW] at h1
    simp at h1
    omega
  have hRt' := hRt s f l hs hl p f' l' hW p'
  have hNextS : p.root.column + o + 1 < p.reduced.size := by rw [p.reduced_size_eq]; omega
  have hNextW : p'.root.column + o + 1 < p'.reduced.size := by
    rw [p'.reduced_size_eq, hf', hRt']; omega
  obtain ⟨dS, _⟩ := stS.column_data hl hNextS
  obtain ⟨dW, _⟩ := stW.column_data hl' hNextW
  exact WyPto.Mountain.copyColumn_congr dW dS
    (hCand s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW dS dW)

/-- (SS) for `n ≥ 2` from (Rt) and the equality of candidate cells. -/
theorem hypSSgen_of_cand (hRt : HypRt) (hCand : HypCand) : HypSSgen :=
  hypSSgen_of_col hRt (hypColStep_of_cand hRt hCand)

/-- The current top theorem with the (SS) leaf split into (Rt) and the candidate equality. -/
theorem omegaType_eq_weak_of_66pos_Rt_cand_TR (h66 : Hyp66pos) (hRt : HypRt) (hCand : HypCand)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_SSgen_TR h66 (hypSSgen_of_cand hRt hCand) htr

end WyPto.Chain

#print axioms WyPto.Chain.stepW_reduced_eq_block_one
#print axioms WyPto.Chain.physicalBlock_stepW
#print axioms WyPto.Chain.hypSSgen_of_blockStep
#print axioms WyPto.Chain.copyBlock_stepW
#print axioms WyPto.Chain.hypSSgen_of_col
#print axioms WyPto.Chain.hypSSgen_of_cand
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_Rt_cand_TR
