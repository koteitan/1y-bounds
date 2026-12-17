import WyPto.Total.Column
import WyPto.Total.Loop
import WyPto.Official.Recon.CutPredLift
import WyPto.Official.Recon.CutPredBoundary
import OmegaY.Canonical.Totality

/-!
# The official ω-Y expansion is total

`expand_total`: for every sequence `s` that builds a mountain, and every `n`, the official
expansion `s[n]` succeeds.

The loop of `expandDiagram` keeps the invariant `GInv`:

* `Inv`: the prefix is `M(s)` without its last column, and every new column is assembled
  (wy-wo-por);
* `FirstCol`: every new column has its bottom node (wy-wo-por);
* BND*: for every block `i ≥ 1` already started, the boundary column `c_r + w·i` has a node on
  every row `< τ` of the root column.

`Inv` and `FirstCol` give a valid output so far; with BND* every copied column succeeds
(`copyColumn_run`). The copy of `x₀` in block `i - 1` is the boundary column of block `i`, and
it has the root rows by wy-wo-por's `lower_emits_row`, whose two inputs are the positive lift
(`liftPosHolds`) and the clean gap, which follows from BND* of block `i - 1`.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Reserve OmegaY.Official.Recon.CutPredMD

theorem Reached.inTree {ctx : Context} {τ : Row} {d : Nat} {it : Item}
    (h : Reached ctx τ d it) : InTree ctx τ d it := by
  induction h with
  | root hm => exact .root hm
  | child _ hch hc ih => exact .child ih hch hc

/-- **The clean gap from the rows of the boundary column.** -/
theorem cleanGap_of_rows {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    {τ : Row} (hV : MountainValid ctx.result)
    (hrows : ∀ p ∈ realNodes ctx.source ctx.rootColumn, official p.2.row < τ →
      ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = official p.2.row) :
    CleanGap ctx τ := by
  intro d it C csRef cs g hreach hcl hcb _ _ _ _ _ _
  obtain ⟨b, hb', hle⟩ := boundaryOK_of_rows hb hV hrows d it (Reached.inTree hreach)
    (by rw [hcl]; rfl) hcb
  rw [hb']
  omega

/-- The loop invariant of `expandDiagram`. -/
def GInv (M R : Mountain) : Prop :=
  Inv M (M.size - 1) R ∧
    (∀ c (hc : c < R.size), M.size - 1 ≤ c → FirstCol (R.extract 0 c) R[c]) ∧
    ∀ (t : Cell) (root : Ref), M[M.size - 1]?.bind (·.back?) = some t → t.left = some root →
      root.column < M.size - 1 → ∀ i, 1 ≤ i → BoundaryRootRowsAt R M t root i

theorem brr_short {M R : Mountain} {t : Cell} {root : Ref} (hs : R.size ≤ M.size - 1)
    (hcr : root.column < M.size - 1) {i : Nat} (hi : 1 ≤ i) : BoundaryRootRowsAt R M t root i := by
  intro hB
  have : M.size - 1 - root.column ≤ (M.size - 1 - root.column) * i :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem gInv_pop (M : Mountain) : GInv M M.pop :=
  ⟨inv_pop, fun c hc hx => by simp at hc; omega,
    fun _ _ _ _ hcr _ hi => brr_short (by simp) hcr hi⟩

theorem gInv_extract (M : Mountain) : GInv M (M.extract 0 (M.size - 1)) :=
  ⟨inv_extract (by omega), fun c hc hx => by simp at hc; omega,
    fun _ _ _ _ hcr _ hi => brr_short (by simp) hcr hi⟩

theorem extract_size_self (R : Mountain) : R.extract 0 R.size = R := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

theorem extract_push_size (R : Mountain) (col : Column) : (R.push col).extract 0 R.size = R := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]
    simp

theorem extract_push_lt (R : Mountain) (col : Column) {c : Nat} (hc : c < R.size) :
    (R.push col).extract 0 c = R.extract 0 c := by
  apply Array.ext
  · simp
    omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]

theorem realNodes_push_lt {R : Mountain} {col : Column} {B : Nat} (hB : B < R.size) :
    realNodes (R.push col) B = realNodes R B := by
  have : (R.push col)[B]? = R[B]? := by
    rw [Array.getElem?_push]
    simp [show B ≠ R.size by omega]
  unfold realNodes
  rw [this]

/-- **One step of the loop.** -/
theorem gInv_step {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M) {t : Cell}
    {root : Ref} (htop : M[M.size - 1]?.bind (·.back?) = some t) (hroot : t.left = some root)
    (hτ : official t.row ≠ 0) (hcr : root.column < M.size - 1) {copies i x : Nat}
    (hx : x ∈ blockColumns root.column (M.size - 1) copies i) {R : Mountain} (hG : GInv M R)
    (hsize : R.size = x + (M.size - 1 - root.column) * i) :
    Run (Official.copyColumn ⟨M, R, x, i, root.column, M.size - 1 - root.column, M.size - 1⟩
      (official t.row)) (fun col => GInv M (R.push col)) := by
  obtain ⟨hxgt, hxle⟩ := mem_blockColumns hcr hx
  have hTop : Top s M t root := ⟨hb, htop, hτ, hroot, hcr⟩
  have hctx : RunCtx s ⟨M, R, x, i, root.column, M.size - 1 - root.column, M.size - 1⟩ t root :=
    ⟨hTop, rfl, rfl, hxgt, hxle, hsize⟩
  obtain ⟨hInv, hFirst, hBRR⟩ := hG
  have hRs : M.size - 1 ≤ R.size := hInv.1
  have hBasic : Basic R := by
    have := basic_extract hb hInv hFirst (R.size - (M.size - 1)) (by omega)
    rwa [show M.size - 1 + (R.size - (M.size - 1)) = R.size by omega, extract_size_self] at this
  have hV := hBasic.valid
  have hrows : ∀ p ∈ realNodes M root.column, official p.2.row < official t.row →
      ∃ q ∈ realNodes R (root.column + (M.size - 1 - root.column) * i),
        official q.2.row = official p.2.row := by
    intro p hp hpτ
    by_cases hi : i = 0
    · subst hi
      have hre : realNodes R root.column = realNodes M root.column := by
        unfold realNodes
        rw [hInv.2.1 _ hcr]
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [hre]
      exact ⟨p, hp, rfl⟩
    · have hlt : root.column + (M.size - 1 - root.column) * i < R.size := by
        rw [hsize]
        omega
      exact hBRR t root htop hroot hcr i (by omega) hlt p hp hpτ
  obtain ⟨col, hcol, -⟩ := copyColumn_run hctx hV hrows
  refine ⟨col, hcol, ?_⟩
  refine ⟨inv_push hInv (by omega) (copyColumn_newCol _ _ col hcol), ?_, ?_⟩
  · intro c hc hx0
    by_cases hcR : c = R.size
    · subst hcR
      simp only [Array.getElem_push_eq]
      rw [extract_push_size]
      exact copyColumn_first hctx col hcol
    · have hOld : c < R.size := by simp only [Array.size_push] at hc; omega
      simp only [Array.getElem_push_lt hOld]
      rw [extract_push_lt R col hOld]
      exact hFirst c hOld hx0
  · intro t' root' htop' hroot' _ j hj hBs p hp hpτ
    rw [htop] at htop'
    cases htop'
    rw [hroot] at hroot'
    cases hroot'
    by_cases hB : root.column + (M.size - 1 - root.column) * j < R.size
    · obtain ⟨q, hq, hqr⟩ := hBRR t root htop hroot hcr j hj hB p hp hpτ
      exact ⟨q, by rw [realNodes_push_lt hB]; exact hq, hqr⟩
    · have hBeq : root.column + (M.size - 1 - root.column) * j = R.size := by
        simp only [Array.size_push] at hBs
        omega
      obtain ⟨rfl, hij⟩ := boundary_source (i := j) hcr (by omega) hx (by rw [hBeq, hsize])
      obtain ⟨es, hes, hasm⟩ := Classification.copyColumn_emitsT hcol
      have hLc : LastCtx s M t root
          ⟨M, R, M.size - 1, i, root.column, M.size - 1 - root.column, M.size - 1⟩ :=
        ⟨hTop, rfl, rfl, rfl, rfl⟩
      obtain ⟨col', hcol'⟩ : ∃ col', M[M.size - 1]? = some col' := by
        cases h : M[M.size - 1]? with
        | none => rw [h] at htop; cases htop
        | some c => exact ⟨c, rfl⟩
      have hback : col'.back? = some t := by
        rw [hcol'] at htop
        simpa using htop
      have HLP := liftPosHolds s M col' t root hb hcol' hback hroot hcr
        ⟨M, R, M.size - 1, i, root.column, M.size - 1 - root.column, M.size - 1⟩ rfl rfl rfl
        hxgt hxle
      have HCG : (⟨M, R, M.size - 1, i, root.column, M.size - 1 - root.column,
          M.size - 1⟩ : Context).block ≠ 0 → CleanGap
          ⟨M, R, M.size - 1, i, root.column, M.size - 1 - root.column, M.size - 1⟩
          (official t.row) := fun _ => cleanGap_of_rows hb hV hrows
      obtain ⟨e, he, her⟩ := lower_emits_row hLc HLP HCG hp hpτ hes
      obtain ⟨k, hk, hek⟩ := List.getElem_of_mem he
      obtain ⟨_, hcells⟩ := Classification.assemble_spec hasm
      obtain ⟨cell, hcell, hrow, _⟩ := hcells k (by simpa using hk)
      refine ⟨(⟨root.column + (M.size - 1 - root.column) * j, k + 1⟩, cell),
        mem_realNodes_iff.mpr ⟨col, k, ?_, hcell, rfl⟩, ?_⟩
      · rw [hBeq]
        simp
      · simp only
        rw [hrow, List.getElem_map, hek, her]
        exact JumpLaw.official_stored _

/-- **The official expansion diagram succeeds**, keeping `GInv`. -/
theorem expandDiagram_total {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M)
    (hne : s ≠ []) (copies : Nat) : Run (Official.expandDiagram s copies) (GInv M) :=
  expandDiagram_run hb copies (GInv M) (fun _ _ _ _ => gInv_pop M)
    (fun _ _ htop hroot hτ _ hcr => ⟨gInv_extract M,
      fun _ _ _ hx R hG hsize => gInv_step hb htop hroot hτ hcr hx hG hsize⟩)
    hne (build_valid_of_success hb)

/-- **The official ω-Y expansion is total**: `s[n]` is defined for every sequence `s` that
builds a mountain and every `n`. -/
theorem expand_total {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M) (n : Nat) :
    ∃ out, Official.expand s n = .ok out := by
  by_cases hne : s = []
  · subst hne
    refine expand_of_diagram ⟨#[], expandDiagram_nil n, by simp⟩
  · refine expand_of_diagram (run_mono (expandDiagram_total hb hne n) (fun R hG => ?_))
    obtain ⟨hInv, hFirst, -⟩ := hG
    have hRs : M.size - 1 ≤ R.size := hInv.1
    have hBasic := basic_extract hb hInv hFirst (R.size - (M.size - 1)) (by omega)
    rw [show M.size - 1 + (R.size - (M.size - 1)) = R.size by omega, extract_size_self]
      at hBasic
    intro col hcol
    obtain ⟨c, hc, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hcol)
    have := (hBasic.valid c hc).size_ge_two
    omega

/-- **Conjecture T.** For every legal sequence `s` (empty, or `1` followed by positive values)
and every `n`, the official expansion `s[n]` succeeds. -/
theorem expand_total_legal {s : List Nat} (hs : Canonical.Legal s) (n : Nat) :
    ∃ out, Official.expand s n = .ok out := by
  obtain ⟨M, hb, -⟩ := Canonical.build_total hs
  exact expand_total hb n

end WyPto.Total

#print axioms WyPto.Total.expand_total_legal
#print axioms WyPto.Total.expandDiagram_total
#print axioms WyPto.Total.expand_total
