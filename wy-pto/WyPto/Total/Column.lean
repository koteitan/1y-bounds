import WyPto.Total.Order
import WyPto.Official.Recon.PBStageBRootZero
import WyPto.Official.Recon.Certificate
import OmegaY.Expansion.FinishGeometry
import OmegaY.Expansion.BoundarySelection

/-!
# One copied column succeeds

`assemble_run`: the emits of a column are assembled into a column when they are not empty,
contain row `0`, increase strictly and are good, and the output so far is valid.

`copyColumn_run`: copying a column of `M(s)` into block `i` succeeds when the output so far
is valid and its boundary column has the root rows below `τ` (BND*).
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Reserve

theorem run_mapM_forall₂ {ε α β : Type} (f : α → Except ε β) (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, Run (f a) (P a)) → Run (l.mapM f) (List.Forall₂ P l)
  | [], _ => run_pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact run_bind (h a List.mem_cons_self) (fun b hb =>
      run_bind (run_mapM_forall₂ f P l (fun c hc => h c (List.mem_cons_of_mem _ hc)))
        (fun bs hbs => run_pure (.cons hb hbs)))

theorem pairwise_zip_tail {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ pr ∈ l.zip l.tail, R pr.1 pr.2
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    intro pr hpr
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact List.rel_of_pairwise_cons h List.mem_cons_self
    · exact pairwise_zip_tail h.of_cons pr (by simpa using hpr)

theorem stored_pos (r : Row) : (0 : Row) < stored r :=
  lt_of_le_of_ne (Row.zero_le _) (stored_ne_zero r).symm

theorem one_lt_stored {r : Row} (h : r ≠ 0) : (1 : Row) < stored r := by
  have := stored_strictMono (lt_of_le_of_ne (Row.zero_le r) (Ne.symm h))
  rwa [stored_zero] at this

/-- The cell made from an emit, as far as `finish` needs it. -/
def CellOK (R : Mountain) (e : Emit) (c : Cell) : Prop :=
  c.row = stored e.row ∧ (e.row ≠ 0 →
    ∃ ref parent, c.left = some ref ∧ lookup R ref = .ok parent ∧ 0 < parent.value)

theorem forall₂_rows {R : Mountain} :
    ∀ {es : List Emit} {cs : List Cell}, List.Forall₂ (CellOK R) es cs →
      cs.map Cell.row = es.map (fun e => stored e.row)
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [h.1, forall₂_rows rest]

/-- **Assembling succeeds.** -/
theorem assemble_run {ctx : Context} {emits : List Emit} (hV : MountainValid ctx.result)
    (hsize : ctx.result.size = ctx.x + ctx.width * ctx.block) (hx : ctx.rootColumn < ctx.x)
    (hz : ∃ e ∈ emits, e.row = 0) (hsort : emits.Pairwise (fun e e' => e.row < e'.row))
    (hgood : ∀ e ∈ emits, EmitGood ctx e) : Run (assemble ctx emits) (fun _ => True) := by
  unfold assemble
  have hne : emits.isEmpty = false := by
    obtain ⟨e, he, _⟩ := hz
    cases emits with
    | nil => simp at he
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, if_false]
  refine run_bind (Q := fun _ => True) (run_mono (run_forIn (fun _ _ => True) []
    (emits.zip emits.tail) _ _ trivial ?_) (fun _ _ => trivial)) (fun _ _ => ?_)
  · intro p pr ⟨q, hq⟩ b _
    have hmem : pr ∈ emits.zip emits.tail := by rw [hq]; simp
    have hlt := pairwise_zip_tail hsort pr hmem
    rw [if_neg (not_not.mpr hlt)]
    exact run_pure ⟨_, rfl, trivial⟩
  · refine run_bind (run_mapM_forall₂ _ (CellOK ctx.result) emits ?_) (fun cells hF => ?_)
    · intro e he
      obtain ⟨hg1, hg2⟩ := hgood e he
      cases hl : e.leftColumn with
      | none =>
        have h0 := hg2 hl
        dsimp only
        rw [if_pos h0]
        exact run_pure ⟨rfl, fun h => absurd h0 h⟩
      | some p =>
        have hp := hg1 p hl
        dsimp only
        have hq : (if ctx.rootColumn ≤ p then p + ctx.width * ctx.block else p) <
            ctx.result.size := by
          rw [hsize]; split_ifs <;> omega
        generalize (if ctx.rootColumn ≤ p then p + ctx.width * ctx.block else p) = q at hq ⊢
        obtain ⟨ref, href⟩ := below_positive_total hV hq (stored_pos e.row)
        refine run_bind (Q := fun r => r = ref) ⟨ref, by simp [liftE, href, Except.mapError],
          rfl⟩ (fun r hr => ?_)
        subst hr
        refine run_pure ⟨rfl, fun hne0 => ?_⟩
        have hcol := Array.getElem?_eq_getElem hq
        obtain ⟨hsame, cell, hcell, _⟩ := below_result hcol href
        have hCV := hV q hq
        have hsz := hCV.size_ge_two
        have hb1 : ctx.result[q][1]? = some ctx.result[q][1] := Array.getElem?_eq_getElem (by omega)
        have hbrow := hCV.bottom_row _ hb1
        have h1 : 1 ≤ r.index :=
          below_max_index hcol href hb1 (by rw [hbrow]; exact one_lt_stored hne0)
        have hpos := hCV.real_positive r.index cell hcell (by omega)
        refine ⟨r, cell, rfl, ?_, hpos⟩
        have hca : cellAt ctx.result r = .ok cell :=
          cellAt_ok_iff.mpr ⟨ctx.result[q], by rw [hsame]; exact hcol, hcell⟩
        simp [lookup, hca, Except.mapError]
    · have hrows := forall₂_rows hF
      have hsorted : (cells.map Cell.row).Pairwise (· < ·) := by
        rw [hrows, List.pairwise_map]
        exact hsort.imp (fun h => stored_strictMono h)
      have hFI : FinishInput ctx.result (phantom :: cells) := {
        rows_nodup := by
          rw [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, hsorted.imp ne_of_lt⟩
          intro hmem
          rw [hrows] at hmem
          obtain ⟨e, _, he⟩ := List.mem_map.mp hmem
          exact stored_ne_zero e.row he
        phantom_mem := List.mem_cons_self
        bottom_mem := by
          obtain ⟨e, he, he0⟩ := hz
          obtain ⟨c, hc, hce⟩ := CutPredMD.forall₂_left hF e he
          exact ⟨c, List.mem_cons_of_mem _ hc, by rw [hce.1, he0, stored_zero]⟩
        parents_above_one := by
          intro c hc h1
          rcases List.mem_cons.mp hc with rfl | hc
          · exact absurd h1 (not_lt.mpr (Row.zero_le _))
          · obtain ⟨e, _, hce⟩ := forall₂_mem_right hF c hc
            refine hce.2 (fun h0 => ?_)
            rw [hce.1, h0, stored_zero] at h1
            exact lt_irrefl _ h1 }
      obtain ⟨col, hcol, _⟩ := hFI.finish
      exact ⟨col, by simp [liftE, hcol, Except.mapError], trivial⟩

theorem realNodes_official_lt {M : Mountain} (hV : MountainValid M) {c : Nat} {p q : Ref × Cell}
    (hp : p ∈ realNodes M c) (hq : q ∈ realNodes M c) (h : p.1.index < q.1.index) :
    official p.2.row < official q.2.row := by
  obtain ⟨col, k, hc, hcell, hp1⟩ := mem_realNodes_iff.mp hp
  obtain ⟨col', k', hc', hcell', hq1⟩ := mem_realNodes_iff.mp hq
  have hcc : col' = col := Option.some.inj (hc'.symm.trans hc)
  subst hcc
  obtain ⟨hcs, hcol⟩ := Array.getElem?_eq_some_iff.mp hc
  have hCV := hV c hcs
  rw [hcol] at hCV
  rw [hp1, hq1] at h
  have hlt := hCV.rows_strict (k + 1) (k' + 1) p.2 q.2 hcell hcell' (by simpa using h)
  exact official_strictMono (realNodes_row_one_le hV hp) hlt

theorem lowerItems_mem {τ : Row} {d : Nat} {it : Item} (h : (d, it) ∈ lowerItems τ) :
    1 ≤ d ∧ it.target = it.source := by
  simp only [lowerItems, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map] at h
  obtain ⟨k, _, j, _, he⟩ := h
  obtain ⟨hd, rfl⟩ := Prod.mk.inj he.symm
  exact ⟨by omega, rfl⟩

/-- **One copied column succeeds.** -/
theorem copyColumn_run {s : List Nat} {ctx : Context} {t : Cell} {root : Ref}
    (hctx : RunCtx s ctx t root) (hV : MountainValid ctx.result)
    (hrows : ∀ p ∈ realNodes ctx.source ctx.rootColumn, official p.2.row < official t.row →
      ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = official p.2.row) :
    Run (Official.copyColumn ctx (official t.row)) (fun _ => True) := by
  have hb := hctx.top.build
  have hVs := build_valid_of_success hb
  have hx : ctx.rootColumn < ctx.x := hctx.xgt
  have hτ0 : official t.row ≠ 0 := hctx.top.real
  have hBnd := boundaryOK_of_rows (τ := official t.row) hb hV hrows
  unfold Official.copyColumn
  dsimp only
  -- the lower part
  let LowInv : List (Nat × Item) → List Emit → Prop := fun p emits =>
    (p = [] → emits = []) ∧ (p ≠ [] → ∃ e rest, emits = e :: rest ∧ e.row = 0) ∧
    emits.Pairwise (fun e e' => e.row < e'.row) ∧ (∀ e ∈ emits, EmitGood ctx e) ∧
    ∀ e ∈ emits, ∃ a ∈ p, inRegion a.1 a.2.source e.row = true
  refine run_bind (Q := LowInv (lowerItems (official t.row)))
    (run_mono (run_forIn LowInv [] (lowerItems (official t.row)) [] _
      ⟨fun _ => rfl, fun h => absurd rfl h, List.Pairwise.nil, by simp, by simp⟩ ?_)
      (fun r h => by rwa [List.nil_append] at h)) ?_
  · intro p x ⟨q, hq⟩ emits hI
    rw [List.nil_append] at hI ⊢
    obtain ⟨d, it⟩ := x
    have hmemL : (d, it) ∈ lowerItems (official t.row) := by rw [hq]; simp
    obtain ⟨hd1, hts⟩ := lowerItems_mem hmemL
    have hT : InTree ctx (official t.row) d it := InTree.root hmemL
    obtain ⟨out, hout, -⟩ := runItem_run hb hx (official t.row) hBnd d it hT
      (lowerItems_inv ctx _ _ hmemL)
    obtain ⟨hsort, hreg⟩ := runItem_props hb d it out hT hout
    dsimp only
    refine run_bind (Q := fun o => o = out) ⟨out, hout, rfl⟩ (fun o ho => ?_)
    rw [ho]
    refine run_pure ⟨_, rfl, ?_⟩
    obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := hI
    have hsep := Classification.Proofs.ChainCorr.Inner.lowerItems_sep (official t.row)
    rw [hq] at hsep
    refine ⟨fun h => by simp at h, fun _ => ?_, ?_, ?_, ?_⟩
    · by_cases hp0 : p = []
      · subst hp0
        rw [hI0 rfl, List.nil_append]
        obtain ⟨rest, hlow⟩ := lowerItems_head hτ0
        rw [hlow] at hq
        simp only [List.nil_append, List.cons.injEq] at hq
        obtain ⟨hx1, _⟩ := hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx1
        obtain ⟨e, rest', he, he0, _⟩ := runItem_first hctx _ (len_pos_of_ne hτ0) le_rfl _
          (FP_plain ctx _) out hout
        exact ⟨e, rest', he, he0⟩
      · obtain ⟨e, rest, he, he0⟩ := hI1 hp0
        exact ⟨e, rest ++ out, by rw [he]; rfl, he0⟩
    · refine List.pairwise_append.mpr ⟨hI2, hsort, fun e he e' he' => ?_⟩
      obtain ⟨a, ha, hea⟩ := hI4 e he
      have hrel := (List.pairwise_append.mp hsep).2.2 a ha (d, it) List.mem_cons_self
      exact hrel _ _ hea (by rw [← hts]; exact (hreg e' he').1 hd1)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hI3 e he
      · exact (hreg e he).2
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨a, ha, h⟩ := hI4 e he
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · exact ⟨(d, it), List.mem_append_right _ (List.mem_singleton_self _),
          by rw [← hts]; exact (hreg e he).1 hd1⟩
  · intro emits hlow
    obtain ⟨_, hL1, hL2, hL3, hL4⟩ := hlow
    have hne : lowerItems (official t.row) ≠ [] := by
      obtain ⟨rest, h⟩ := lowerItems_head hτ0
      rw [h]
      simp
    obtain ⟨e0, rest0, he0, he00⟩ := hL1 hne
    have hlowτ : ∀ e ∈ emits, e.row < official t.row := by
      intro e he
      obtain ⟨a, ha, hin⟩ := hL4 e he
      exact CutPredMD.lt_of_lowerRegion
        (InTree.root (ctx := ctx) (d := a.1) (it := a.2) ha).reached.lower hin
    generalize hxa : (if ctx.x = ctx.lastColumn then ctx.rootColumn else ctx.x) = xa
    have hxa_le : xa ≤ ctx.x := by rw [← hxa]; split_ifs <;> omega
    let UpInv : List (Ref × Cell) → List Emit → Prop := fun p emits =>
      (∃ e rest, emits = e :: rest ∧ e.row = 0) ∧ emits.Pairwise (fun e e' => e.row < e'.row) ∧
        (∀ e ∈ emits, EmitGood ctx e) ∧
        ∀ e ∈ emits, e.row < official t.row ∨ ∃ n ∈ p, official n.2.row = e.row
    refine run_bind (Q := UpInv (realNodes ctx.source xa))
      (run_mono (run_forIn UpInv [] (realNodes ctx.source xa) emits _
        ⟨⟨e0, rest0, he0, he00⟩, hL2, hL3, fun e he => Or.inl (hlowτ e he)⟩ ?_)
        (fun r h => by rwa [List.nil_append] at h)) (fun emits' hup => ?_)
    · intro p x ⟨q, hq⟩ em hI
      rw [List.nil_append] at hI ⊢
      obtain ⟨r, cell⟩ := x
      have hmem : (r, cell) ∈ realNodes ctx.source xa := by rw [hq]; simp
      obtain ⟨hrc, hri, hrcell⟩ := Classification.mem_realNodes hmem
      dsimp only
      split
      · rename_i hge
        have hxa0 : 0 < xa := by
          by_contra h0
          have h0' : xa = 0 := by omega
          rw [h0'] at hmem
          have h00 := LowerPB.StageB.col0_row hb hmem
          simp only at h00
          rw [h00] at hge
          exact hτ0 (le_antisymm hge (Row.zero_le _))
        refine run_bind (leftColumn_run hVs hrcell hri (by omega)) (fun pc hpc => ?_)
        refine run_pure ⟨_, rfl, ?_⟩
        obtain ⟨⟨e, rest, he, he0⟩, hI2, hI3, hI4⟩ := hI
        refine ⟨⟨e, rest ++ _, by rw [he]; rfl, he0⟩, ?_, ?_, ?_⟩
        · refine List.pairwise_append.mpr ⟨hI2, List.pairwise_singleton _ _,
            fun e1 he1 e2 he2 => ?_⟩
          simp only [List.mem_singleton] at he2
          subst he2
          rcases hI4 e1 he1 with h | ⟨n, hn, hnr⟩
          · exact lt_of_lt_of_le h hge
          · rw [← hnr]
            have hnmem : n ∈ realNodes ctx.source xa := by rw [hq]; simp [hn]
            have hpw := realNodes_pairwise ctx.source xa
            rw [hq] at hpw
            have hidx := (List.pairwise_append.mp hpw).2.2 n hn (r, cell) List.mem_cons_self
            exact realNodes_official_lt hVs hnmem hmem hidx
        · intro e1 he1
          rcases List.mem_append.mp he1 with h | h
          · exact hI3 e1 h
          · simp only [List.mem_singleton] at h
            subst h
            refine ⟨fun p' hp' => ?_, fun h => by cases h⟩
            cases hp'
            simp only at hrc hpc
            omega
        · intro e1 he1
          rcases List.mem_append.mp he1 with h | h
          · rcases hI4 e1 h with h' | ⟨n, hn, hnr⟩
            · exact Or.inl h'
            · exact Or.inr ⟨n, List.mem_append_left _ hn, hnr⟩
          · simp only [List.mem_singleton] at h
            subst h
            exact Or.inr ⟨(r, cell), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · refine run_pure ⟨_, rfl, ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hI
        refine ⟨h1, h2, h3, fun e he => ?_⟩
        rcases h4 e he with h | ⟨n, hn, hnr⟩
        · exact Or.inl h
        · exact Or.inr ⟨n, List.mem_append_left _ hn, hnr⟩
    · obtain ⟨⟨e, rest, he, he0⟩, h2, h3, _⟩ := hup
      exact assemble_run hV hctx.size hx ⟨e, by rw [he]; exact List.mem_cons_self, he0⟩ h2 h3

end WyPto.Total

#print axioms WyPto.Total.assemble_run
#print axioms WyPto.Total.copyColumn_run
