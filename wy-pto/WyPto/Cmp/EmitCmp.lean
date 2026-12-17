import WyPto.Cmp.MkBuild
import WyPto.Cmp.ColumnMono
import WyPto.Official.Recon.JumpLawBase

/-!
# Comparing two assembled columns (notes/10-kk.md Proposition 10.8)

A column is assembled from its list of emitted pairs `(θ, ℓ)`: the node `k + 1` has the stored row
of `θ_k` and its left endpoint in the output column `φ_i(ℓ_k)`. Two lists for the same column that
first differ at `k` by (E) — the first list ends, or its `θ` is higher, or the `θ` are equal and its
`ℓ` is further left — give columns with `◁`. The rows alone decide this; unlike the paper (Lemma
10.7), no canonical search is needed, because `◁` (`ColLt`) compares rows first.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Recon.JumpLaw (legCol assemble_below)

theorem assemble_zero {ctx : Context} {emits : List Emit} {col : Column}
    (h : assemble ctx emits = .ok col) :
    ∃ c0 : Cell, col[0]? = some c0 ∧ c0.row = 0 ∧ c0.left = none := by
  unfold assemble at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hE : emits.isEmpty = true
  · rw [if_pos hE] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  · rw [if_neg hE] at h
    split at h
    · cases h
    · rename_i u hloop
      have hrows := OmegaY.Official.Classification.forIn_check_ok
        (fun pair : Emit × Emit => pair.1.row < pair.2.row)
        (Except.error Error.rowsNotIncreasing) (fun r h' => by cases h') _ _ hloop
      split at h
      · cases h
      · rename_i cells hcells
        obtain ⟨hlen, hall⟩ := OmegaY.Official.Classification.mapM_except_spec _ _ _ hcells
        have hcell : ∀ k (hk : k < emits.length) (hk' : k < cells.length),
            cells[k].row = stored emits[k].row ∧
            (emits[k].leftColumn = none → emits[k].row = 0) ∧
            ∀ l, emits[k].leftColumn = some l → ∃ ref, cells[k].left = some ref ∧
              Expansion.below ctx.result (legCol ctx l) (stored emits[k].row) = .ok ref := by
          intro k hk hk'
          have hf := hall k hk hk'
          split at hf
          · rename_i p hp
            split at hf
            · cases hf
            · rename_i ref href
              rw [(Except.ok.inj hf).symm]
              refine ⟨rfl, fun h0 => absurd (hp.symm.trans h0) (by simp), ?_⟩
              intro l hl
              rw [hp] at hl
              obtain rfl := Option.some.inj hl
              refine ⟨ref, rfl, ?_⟩
              simp only [liftE, Except.mapError] at href
              split at href
              · cases href
              · rename_i r hr
                cases href
                exact hr
          · rename_i hp
            split at hf
            · rename_i h0
              rw [(Except.ok.inj hf).symm]
              refine ⟨rfl, fun _ => h0, ?_⟩
              intro l hl
              rw [hp] at hl
              cases hl
            · simp [throw, throwThe, MonadExceptOf.throw] at hf
        simp only [liftE, Except.mapError] at h
        split at h
        · cases h
        · rename_i c hfin
          have hc : c = col := Except.ok.inj h
          subst hc
          have hshape := (Expansion.finish_success_spec hfin).1
          have hsorted : (phantom :: cells).Pairwise
              (fun a b : Cell => decide (a.row ≤ b.row) = true) := by
            have hr := OmegaY.Official.Classification.pairwise_of_zip_tail hrows
            have hcr : cells.map Cell.row = emits.map (fun em => stored em.row) := by
              apply List.ext_getElem (by simp [hlen])
              intro k hk1 hk2
              simp only [List.getElem_map]
              exact (hcell k (by simpa using hk2) (by simpa using hk1)).1
            simp only [List.pairwise_cons, decide_eq_true_eq]
            refine ⟨fun a _ => by simp [phantom, Row.zero_le], ?_⟩
            have : (cells.map Cell.row).Pairwise (· ≤ ·) := by
              rw [hcr, List.pairwise_map]
              rw [List.pairwise_map] at hr
              exact hr.imp (fun hlt => OmegaY.Official.Classification.stored_mono (le_of_lt hlt))
            rw [List.pairwise_map] at this
            exact this.imp (fun h' => by simpa using h')
          rw [List.mergeSort_of_pairwise hsorted] at hshape
          obtain ⟨hrowsEq, hleftsEq⟩ := hshape
          have hpos : 0 < c.size := by
            have := congrArg List.length hrowsEq
            simp only [List.length_map, List.length_cons, Array.length_toList] at this
            omega
          refine ⟨c[0], Array.getElem?_eq_getElem hpos, ?_, ?_⟩
          · have := congrArg (fun l => l[0]?) hrowsEq
            simp only [List.getElem?_map, List.getElem?_cons_zero, Array.getElem?_toList,
              Array.getElem?_eq_getElem hpos, Option.map_some, Option.some.injEq] at this
            rw [← this]
            rfl
          · have := congrArg (fun l => l[0]?) hleftsEq
            simp only [List.getElem?_map, List.getElem?_cons_zero, Array.getElem?_toList,
              Array.getElem?_eq_getElem hpos, Option.map_some, Option.some.injEq] at this
            rw [← this]
            rfl

theorem assemble_cells {ctx : Context} {emits : List Emit} {col : Column}
    (h : assemble ctx emits = .ok col) :
    col.size = emits.length + 1 ∧ ∀ k (hk : k < emits.length), ∃ cell : Cell,
      col[k + 1]? = some cell ∧ cell.row = stored emits[k].row ∧
      (emits[k].leftColumn = none → emits[k].row = 0) ∧
      (∀ l, emits[k].leftColumn = some l → ∃ ref, cell.left = some ref ∧
        Expansion.below ctx.result (legCol ctx l) (stored emits[k].row) = .ok ref) ∧
      (emits[k].leftColumn = none → cell.left = some ⟨ctx.result.size - 1, 0⟩) := by
  unfold assemble at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hE : emits.isEmpty = true
  · rw [if_pos hE] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  · rw [if_neg hE] at h
    split at h
    · cases h
    · rename_i u hloop
      have hrows := OmegaY.Official.Classification.forIn_check_ok
        (fun pair : Emit × Emit => pair.1.row < pair.2.row)
        (Except.error Error.rowsNotIncreasing) (fun r h' => by cases h') _ _ hloop
      split at h
      · cases h
      · rename_i cells hcells
        obtain ⟨hlen, hall⟩ := OmegaY.Official.Classification.mapM_except_spec _ _ _ hcells
        have hcell : ∀ k (hk : k < emits.length) (hk' : k < cells.length),
            cells[k].row = stored emits[k].row ∧
            (emits[k].leftColumn = none → emits[k].row = 0) ∧
            (∀ l, emits[k].leftColumn = some l → ∃ ref, cells[k].left = some ref ∧
              Expansion.below ctx.result (legCol ctx l) (stored emits[k].row) = .ok ref) ∧
            (emits[k].leftColumn = none → cells[k].left = some ⟨ctx.result.size - 1, 0⟩) := by
          intro k hk hk'
          have hf := hall k hk hk'
          split at hf
          · rename_i p hp
            split at hf
            · cases hf
            · rename_i ref href
              rw [(Except.ok.inj hf).symm]
              refine ⟨rfl, fun h0 => absurd (hp.symm.trans h0) (by simp), ?_,
                fun hn => absurd (hp.symm.trans hn) (by simp)⟩
              intro l hl
              rw [hp] at hl
              obtain rfl := Option.some.inj hl
              refine ⟨ref, rfl, ?_⟩
              simp only [liftE, Except.mapError] at href
              split at href
              · cases href
              · rename_i r hr
                cases href
                exact hr
          · rename_i hp
            split at hf
            · rename_i h0
              rw [(Except.ok.inj hf).symm]
              refine ⟨rfl, fun _ => h0, ?_, fun _ => rfl⟩
              intro l hl
              rw [hp] at hl
              cases hl
            · simp [throw, throwThe, MonadExceptOf.throw] at hf
        simp only [liftE, Except.mapError] at h
        split at h
        · cases h
        · rename_i c hfin
          have hc : c = col := Except.ok.inj h
          subst hc
          have hshape := (Expansion.finish_success_spec hfin).1
          have hsorted : (phantom :: cells).Pairwise
              (fun a b : Cell => decide (a.row ≤ b.row) = true) := by
            have hr := OmegaY.Official.Classification.pairwise_of_zip_tail hrows
            have hcr : cells.map Cell.row = emits.map (fun em => stored em.row) := by
              apply List.ext_getElem (by simp [hlen])
              intro k hk1 hk2
              simp only [List.getElem_map]
              exact (hcell k (by simpa using hk2) (by simpa using hk1)).1
            simp only [List.pairwise_cons, decide_eq_true_eq]
            refine ⟨fun a _ => by simp [phantom, Row.zero_le], ?_⟩
            have : (cells.map Cell.row).Pairwise (· ≤ ·) := by
              rw [hcr, List.pairwise_map]
              rw [List.pairwise_map] at hr
              exact hr.imp (fun hlt => OmegaY.Official.Classification.stored_mono (le_of_lt hlt))
            rw [List.pairwise_map] at this
            exact this.imp (fun h' => by simpa using h')
          rw [List.mergeSort_of_pairwise hsorted] at hshape
          obtain ⟨hrowsEq, hleftsEq⟩ := hshape
          have hsize : c.size = cells.length + 1 := by
            have := congrArg List.length hrowsEq
            simp only [List.length_map, List.length_cons, Array.length_toList] at this
            omega
          refine ⟨by omega, ?_⟩
          intro k hk
          have hk' : k < cells.length := by omega
          have hkc : k + 1 < c.size := by omega
          obtain ⟨hrow, hnone, hsome, hnl⟩ := hcell k hk hk'
          have hcrow : c[k + 1].row = cells[k].row := by
            have := congrArg (fun l => l[k + 1]?) hrowsEq
            simp only [List.getElem?_map, List.getElem?_cons_succ, Array.getElem?_toList,
              List.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hkc, Option.map_some,
              Option.some.injEq] at this
            exact this.symm
          have hcleft : c[k + 1].left = cells[k].left := by
            have := congrArg (fun l => l[k + 1]?) hleftsEq
            simp only [List.getElem?_map, List.getElem?_cons_succ, Array.getElem?_toList,
              List.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hkc, Option.map_some,
              Option.some.injEq] at this
            exact this.symm
          refine ⟨c[k + 1], Array.getElem?_eq_getElem hkc, by rw [hcrow, hrow], hnone, ?_,
            fun hn => by rw [hcleft]; exact hnl hn⟩
          intro l hl
          obtain ⟨ref, href, hb⟩ := hsome l hl
          exact ⟨ref, by rw [hcleft, href], hb⟩



/-- **(E)** at the first difference of two lists of emitted pairs for the same column: the first
list ends there, or its row is higher, or the rows are equal and its left column is further left. -/
def EmitLt (ctx : Context) (a b : List Emit) : Prop :=
  ∃ k : Nat, (∀ j : Nat, j < k → a[j]? = b[j]?) ∧
    ((a[k]? = none ∧ ∃ y, b[k]? = some y) ∨
     ∃ (x y : Emit), a[k]? = some x ∧ b[k]? = some y ∧
       (y.row < x.row ∨
        (x.row = y.row ∧ OmegaY.Official.Classification.legColumn ctx x <
          OmegaY.Official.Classification.legColumn ctx y)))

private theorem cell_RL_eq {ctx : Context} {a b : List Emit} {ca cb : Column}
    (ha : assemble ctx a = .ok ca) (hb : assemble ctx b = .ok cb) {j : Nat}
    (he : a[j]? = b[j]?) : (ca[j + 1]?).map RL = (cb[j + 1]?).map RL := by
  obtain ⟨hsa, hcella⟩ := assemble_cells ha
  obtain ⟨hsb, hcellb⟩ := assemble_cells hb
  by_cases hja : j < a.length
  · have hjb : j < b.length := by
      by_contra hn
      rw [List.getElem?_eq_getElem hja, List.getElem?_eq_none (by omega)] at he
      cases he
    have heq : a[j] = b[j] := by
      rw [List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjb] at he
      exact Option.some.inj he
    obtain ⟨c1, hc1, hr1, _, hs1, hn1⟩ := hcella j hja
    obtain ⟨c2, hc2, hr2, _, hs2, hn2⟩ := hcellb j hjb
    rw [hc1, hc2]
    simp only [Option.map_some, Option.some.injEq, RL, Prod.mk.injEq]
    refine ⟨by rw [hr1, hr2, heq], ?_⟩
    cases hlc : b[j].leftColumn with
    | none => rw [hn1 (by rw [heq]; exact hlc), hn2 hlc]
    | some l =>
      obtain ⟨r1, hl1, hb1⟩ := hs1 l (by rw [heq]; exact hlc)
      obtain ⟨r2, hl2, hb2⟩ := hs2 l hlc
      rw [heq, hb2, Except.ok.injEq] at hb1
      rw [hl1, hl2, hb1]
  · have hjb : ¬ j < b.length := by
      intro hjb
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hjb] at he
      cases he
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- **Proposition 10.8** (notes/10-kk.md), in rows: (E) gives `◁` for the assembled columns. -/
theorem assemble_colLt {ctx : Context} {a b : List Emit} {ca cb : Column}
    (ha : assemble ctx a = .ok ca) (hb : assemble ctx b = .ok cb) (h : EmitLt ctx a b) :
    ColLt ca cb := by
  obtain ⟨k, hpre, hk⟩ := h
  obtain ⟨hsa, hcella⟩ := assemble_cells ha
  obtain ⟨hsb, hcellb⟩ := assemble_cells hb
  obtain ⟨_, hspa⟩ := OmegaY.Official.Classification.assemble_spec ha
  obtain ⟨_, hspb⟩ := OmegaY.Official.Classification.assemble_spec hb
  refine ⟨k + 1, fun j hj => ?_, ?_⟩
  · rcases j with _ | j
    · obtain ⟨a0, ha0, ha0r, ha0l⟩ := assemble_zero ha
      obtain ⟨b0, hb0, hb0r, hb0l⟩ := assemble_zero hb
      rw [ha0, hb0]
      simp [RL, ha0r, hb0r, ha0l, hb0l]
    · exact cell_RL_eq ha hb (hpre j (by omega))
  · rcases hk with ⟨hak, y, hbk⟩ | ⟨x, y, hak, hbk, hxy⟩
    · left
      have hka : ¬ k < a.length := by
        intro hka; rw [List.getElem?_eq_getElem hka] at hak; cases hak
      have hkb : k < b.length := by
        by_contra hn; rw [List.getElem?_eq_none (by omega)] at hbk; cases hbk
      refine ⟨Array.getElem?_eq_none (by omega), ?_⟩
      exact ⟨cb[k + 1], Array.getElem?_eq_getElem (by omega)⟩
    · right
      have hka : k < a.length := by
        by_contra hn; rw [List.getElem?_eq_none (by omega)] at hak; cases hak
      have hkb : k < b.length := by
        by_contra hn; rw [List.getElem?_eq_none (by omega)] at hbk; cases hbk
      have hx : a[k] = x := by
        rw [List.getElem?_eq_getElem hka] at hak; exact Option.some.inj hak
      have hy : b[k] = y := by
        rw [List.getElem?_eq_getElem hkb] at hbk; exact Option.some.inj hbk
      obtain ⟨c1, hc1, hr1, r1, hl1, hcol1⟩ := hspa k hka
      obtain ⟨c2, hc2, hr2, r2, hl2, hcol2⟩ := hspb k hkb
      refine ⟨c1, c2, hc1, hc2, ?_⟩
      rw [hx] at hr1 hcol1
      rw [hy] at hr2 hcol2
      rcases hxy with hlt | ⟨heq, hlc⟩
      · left
        rw [hr1, hr2]
        exact OmegaY.Official.Recon.stored_strictMono hlt
      · right
        refine ⟨by rw [hr1, hr2, heq], r1, r2, hl1, hl2, ?_⟩
        rw [hcol1, hcol2]
        exact hlc

end WyPto.Cmp
#print axioms WyPto.Cmp.assemble_colLt
