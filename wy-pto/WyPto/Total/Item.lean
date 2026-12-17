import WyPto.Total.Run
import WyPto.Official.Classification.Proofs.StepInnerCleanParent
import WyPto.Official.Classification.Proofs.CutGapAscLeg
import WyPto.Official.Classification.Proofs.CopyShapeMH
import WyPto.Official.Classification.Proofs.LegRowMatchLower

/-!
# Success of the searches inside one copied column

Total-correctness lemmas for the three searches that `childItems` runs on the source mountain
`M(s)`:

* `reachesRoot_run`: the in-row parent search of the ascension test ends within its fuel.
* `ascends_run`: so the ascension test `A(S, x)` never fails.
* `generations_run`: the generation count of case 4 ends within its fuel and never leaves its
  row, as soon as the generation chain from its start reaches the root column.
* `cleanSource`: for a copied root row `C` that passed its ascension test, the column `x` has a
  node on the row `C`, and its generation chain reaches the root column. This uses Phyrion's
  row law (`chain_to_root`) when the finite coefficient of `C` is positive, and the walk of the
  parent search along the generation chain (`inrow_hit`) otherwise.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Reserve
open OmegaY.Official.Classification.Proofs.ChainCorr
open OmegaY.Official.Classification.Proofs.ChainCorr.Inner
open OmegaY.Official.Classification.Proofs.ChainCorr.Inner.Clean

/-! ## Weak locality of a valid mountain -/

theorem cellAt_of_cell? {M : Mountain} {r : Ref} {c : Cell} (h : cell? M r = some c) :
    CellAt M r c := by
  simp only [cell?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨col, hcol, hc⟩ := h
  exact ⟨col, hcol, hc⟩

theorem weakLocal_of_valid {M : Mountain} (hV : MountainValid M) : WeakLocal M := by
  intro current column upper hc hu hpos
  obtain ⟨hcs, hcol⟩ := Array.getElem?_eq_some_iff.mp hc
  have hCV := hV current.column hcs
  rw [hcol] at hCV
  obtain ⟨ref, href⟩ := hCV.stored_exists (current.index + 1) upper hu (by omega) hpos
  obtain ⟨hlt, parent, hpc, _⟩ := hCV.stored_valid _ upper ref hu href
  exact ⟨ref, href, hlt, parent, cellAt_ok_iff.mp hpc⟩

/-! ## The ascension test -/

theorem reachesRoot_run {M : Mountain} (hV : MountainValid M) (cr : Nat) :
    ∀ (f : Nat) (r : Ref), ValidRef M r → r.column - cr < f →
      Run (reachesRoot M cr f r) (fun _ => True)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, r, hr, h => by
    unfold reachesRoot
    by_cases hc : r.column ≤ cr
    · rw [if_pos hc]; exact run_pure trivial
    · rw [if_neg hc]
      obtain ⟨res, hres, hval⟩ := weakParent_total (weakLocal_of_valid hV) hr (by omega)
      refine run_bind (Q := fun o => o = res)
        ⟨res, by simp [liftE, hres, Except.mapError], rfl⟩ ?_
      intro o ho
      subst ho
      cases o with
      | none => exact run_pure trivial
      | some p =>
        obtain ⟨_, _, _, _, _, _, _, _, hlt, _, _⟩ := weakParent_iff_twoLeg.mp hres
        exact reachesRoot_run hV cr f p (hval p rfl) (by omega)

theorem ascends_run {ctx : Context} (hV : MountainValid ctx.source)
    (rho : Option (Ref × Cell)) : Run (ascends ctx rho) (fun _ => True) := by
  unfold ascends
  rcases rho with _ | ⟨_, rc⟩
  · exact run_pure trivial
  · simp only
    cases hn : nodeAt ctx.source ctx.x (referenceRow (official rc.row)) with
    | none => exact run_pure trivial
    | some p =>
      obtain ⟨ref, cl⟩ := p
      obtain ⟨hcol, _, hcell, _⟩ := Classification.nodeAt_spec hn
      simp only at hcol hcell
      exact reachesRoot_run hV _ _ ref ⟨cl, cellAt_of_cell? hcell⟩ (by omega)

/-! ## The generation count -/

theorem generations_run {M : Mountain} (hV : MountainValid M) {cr : Nat} {C : Row} :
    ∀ (f : Nat) (ref : Ref) (cell : Cell) (g : Nat), cell? M ref = some cell →
      (ref.column ≤ cr ∨ ∃ e, Relation.TransGen (GenStep M cr) ref e ∧ e.column ≤ cr) →
      official cell.row = C → ref.column - cr < f →
      Run (generations M cr C f ref cell g) (fun _ => True)
  | 0, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, ref, cell, g, hcell, hch, hrow, hf => by
    unfold generations
    by_cases hc : ref.column ≤ cr
    · rw [if_pos hc]; exact run_pure trivial
    · rw [if_neg hc]
      obtain ⟨e, hre, he⟩ := hch.resolve_left hc
      obtain ⟨b, hstep, hbe⟩ := Relation.TransGen.head'_iff.mp hre
      obtain ⟨_, hb1, ca, cb, l, hca, hl, hbl, hcb, hbrow⟩ := hstep
      have hcc : ca = cell := Option.some.inj (hca.symm.trans hcell)
      subst hcc
      -- the leg column is left of `ref`
      have hlt : l.column < ref.column := by
        simp only [cell?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcell
        obtain ⟨col, hcol, hci⟩ := hcell
        obtain ⟨hcs, hcol'⟩ := Array.getElem?_eq_some_iff.mp hcol
        have hCV := hV ref.column hcs
        rw [hcol'] at hCV
        exact (hCV.stored_valid _ _ l hci hl).1
      refine run_bind (Q := fun p => p = l.column)
        ⟨l.column, by simp [leftColumn, liftE, Expansion.leftOf, hl, Except.mapError, bind,
          Except.bind, pure, Except.pure], rfl⟩ ?_
      intro p hp
      subst hp
      rw [if_neg (by omega)]
      have hnode : nodeAt M l.column C = some (b, cb) := by
        have := Classification.Proofs.CutGap.nodeAt_of_cell hV hcb hb1
        rw [hbl, hbrow, hrow] at this
        exact this
      rw [hnode]
      simp only
      refine generations_run hV f b cb (g + 1) hcb ?_ (by rw [hbrow]; exact hrow) (by omega)
      rcases Relation.ReflTransGen.cases_head hbe with h | ⟨b', hb', hb'e⟩
      · left; rw [← h] at he; exact he
      · by_cases hbc : b.column ≤ cr
        · exact Or.inl hbc
        · exact Or.inr ⟨e, Relation.TransGen.head' hb' hb'e, he⟩

/-! ## The generation chain of a copied root row -/

section Chain

open OmegaY.Geometry OmegaY.Geometry.Frame

/-- **In-row parents walk the generation chain.** If the in-row parents from a real node `r`
of a canonical mountain reach the column `cr` exactly, then the generation chain from `r`
reaches the column `cr`: each in-row parent is found by the parent search, which stays on the
row of `r` and so walks generation steps (`inrow_hit`). -/
theorem genChain_of_reachesRoot {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M)
    {cr : Nat} : ∀ (f : Nat) (r : Ref) (cl : Cell), cell? M r = some cl → 1 ≤ r.index →
      cr < r.column → reachesRoot M cr f r = .ok true →
      ∃ g, Relation.TransGen (GenStep M cr) r g ∧ g.column = cr := by
  have hN := build_normal_of_success hb
  have hO := hN.toOrdered
  intro f
  induction f with
  | zero =>
      intro r cl _ _ _ h
      simp [reachesRoot, throw, throwThe, MonadExceptOf.throw] at h
  | succ f ih =>
      intro r cl hcl hr1 hcr h
      unfold reachesRoot at h
      rw [if_neg (by omega)] at h
      simp only [bind, Except.bind] at h
      cases hw : liftE (Expansion.weakParent M r) with
      | error e => rw [hw] at h; cases h
      | ok wp =>
        rw [hw] at h
        cases wp with
        | none => simp only [pure, Except.pure] at h; cases h
        | some q =>
          simp only at h
          have hqcr := Classification.Proofs.ChainCorr.reachesRoot_column h
          obtain ⟨col, cell, upper, parentCell, hcol, hcell, hup, hleft, hpc, hprow⟩ :=
            Recon.RowLaw.weakParent_some (Reconstruction.liftE_ok hw)
          have hcellr : cell? M r = some cell := by simp [cell?, hcol, hcell]
          have hcc : cell = cl := Option.some.inj (hcellr.symm.trans hcl)
          subst hcc
          have hqc : cell? M q = some parentCell := by
            obtain ⟨column, h1, h2⟩ := cellAt_ok_iff.mp hpc
            simp [cell?, h1, h2]
          have hraw : Reserve.rawParent M r = some q := by
            simp only [Reserve.rawParent, hcol, Option.bind_eq_bind, Option.bind_some, hup, hleft]
          obtain ⟨nr, hnr, hnrcell⟩ := Classification.ControlProof.node_of_cell? hcellr
          have hreal : Frame.Real nr := by
            show 0 < nr.2.val
            have : nr.2.val = r.index := by rw [← hnr]; rfl
            omega
          obtain ⟨nq, hPr, hnq⟩ := P_of_rawParent hN hreal (hnr ▸ hraw)
          obtain ⟨q0, hQ0, hit0⟩ := (P_iff hO).mp hPr
          have hnqcell : (Frame.ofMountain M).cell nq = parentCell := by
            have := Classification.ControlProof.cell?_ref nq
            rw [hnq, hqc] at this
            exact (Option.some.inj this).symm
          have hh : (Frame.ofMountain M).height nq = (Frame.ofMountain M).height nr := by
            show ((Frame.ofMountain M).cell nq).row = ((Frame.ofMountain M).cell nr).row
            rw [hnqcell, hnrcell, hprow]
          have hc : cr ≤ nq.1.val := by
            have : nq.1.val = q.column := by rw [← hnq]; rfl
            omega
          have hstep := inrow_hit (cr := cr) hO hit0 nr hreal hQ0 hh hc
          rw [hnr, hnq] at hstep
          rcases Nat.lt_or_ge cr q.column with hlt | hge
          · -- the chain continues from `q`
            have hq1 : 1 ≤ q.index := by
              show 1 ≤ q.index
              have : nq.2.val = q.index := by rw [← hnq]; rfl
              have h2 : 0 < nq.2.val := Frame.real_of_value_pos hO (Frame.P_value hO hPr).1
              omega
            obtain ⟨g, hg, hgc⟩ := ih q parentCell hqc hq1 hlt h
            exact ⟨g, hstep.trans hg, hgc⟩
          · exact ⟨q, hstep, by omega⟩

end Chain

/-- **The clean source.** For a copied root row `C` that passed its ascension test, the
column `x > cr` has a node on the row `C`, and its generation chain reaches the column `cr`. -/
theorem cleanSource {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    {C : Row} (hasc : AscClean ctx C)
    (hroot : ∃ p ∈ realNodes ctx.source ctx.rootColumn, official p.2.row = C)
    (hx : ctx.rootColumn < ctx.x) :
    ∃ csRef cs, nodeAt ctx.source ctx.x C = some (csRef, cs) ∧
      ∃ g, Relation.TransGen (GenStep ctx.source ctx.rootColumn) csRef g ∧
        g.column = ctx.rootColumn := by
  have hV := build_valid_of_success hb
  obtain ⟨ref, cl, hn, hr⟩ := hasc
  obtain ⟨hrc, hr1, hrcell, hrrow⟩ := Classification.nodeAt_spec hn
  simp only at hrc hr1 hrcell hrrow
  by_cases h0 : 0 < C.coeff 0
  · have hZC := Recon.RowLaw.referenceRow_bump h0
    obtain ⟨cu, hcu, hofu, g, hg, hgc⟩ :=
      chain_to_root hb hZC hroot (ctx.x + 1) ref cl hrcell hr1 hrrow (by rw [hrc]; exact hx) hr
    refine ⟨up ref, cu, ?_, g, hg, hgc⟩
    have := Classification.Proofs.CutGap.nodeAt_of_cell hV hcu (by simp [up])
    rw [hofu] at this
    simpa [up, hrc] using this
  · have hZ : referenceRow C = C := by
      unfold referenceRow
      rw [if_neg h0]
    rw [hZ] at hn hrrow
    refine ⟨ref, cl, hn, ?_⟩
    exact genChain_of_reachesRoot hb (ctx.x + 1) ref cl hrcell hr1 (by rw [hrc]; exact hx) hr

/-! ## The children of an item -/

/-- An item is *marked* if it copies the root row, is shifted, or has its bottom cut. -/
def Marked (it : Item) : Prop := it.clean.isSome ∨ it.offset ≠ 0 ∨ it.cutBottom = true

/-- **The boundary condition (open).** A marked item with a copied root row whose bottom is not
cut finds a node of the boundary column in its target region, at a height at least that of the
root top in its source region. -/
def BoundaryOK (ctx : Context) (d : Nat) (it : Item) : Prop :=
  it.clean.isSome → it.cutBottom = false →
    ∃ b, topIn ctx.result ctx.boundary d it.target = some b ∧
      heightOf d (topIn ctx.source ctx.rootColumn d it.source) ≤ heightOf d (some b)

/-- **The marked children have the root slot as source.** Every marked child of an item comes
from a region where `x` ascends, and its source is the slot of the root top. -/
theorem childItems_marked {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) :
    ∀ c ∈ cs, Marked c → ∃ ρr ρc, topIn ctx.source ctx.rootColumn (d + 2) it.source = some (ρr, ρc) ∧
      ascends ctx (some (ρr, ρc)) = .ok true ∧
      c.source = slot (d + 2) it.source ((official ρc.row).coeff d) := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  generalize hrhoEq : topIn ctx.source ctx.rootColumn (d + 2) it.source = rho at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · rename_i v hv
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          intro c hc hm
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          simp [Marked] at hm
      · rename_i hasc
        have hvt : v = true := by simpa using hasc
        subst hvt
        obtain ⟨r, cl, rfl⟩ : ∃ r cl, rho = some (r, cl) := by
          cases rho with
          | none => simp [ascends, pure, Except.pure] at hv
          | some p => exact ⟨p.1, p.2, rfl⟩
        have hH : heightOf (d + 2) (some (r, cl)) = (official cl.row).coeff d := by
          simp [heightOf, height]
        simp only [hH] at h
        split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            intro c hc hm
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            refine ⟨r, cl, rfl, hv, ?_⟩
            split_ifs at hm ⊢ with h1 h2
            all_goals first
              | (exfalso; simp [Marked] at hm; done)
              | (dsimp only; done)
              | (simp only [Marked, Option.isSome_none, Bool.false_eq_true, ne_eq,
                  not_true_eq_false, decide_eq_true_eq, false_or, Option.isSome_some,
                  true_or] at hm
                 obtain ⟨_, hj⟩ := hm
                 show slot _ _ _ = slot _ _ _
                 congr 1
                 rw [hj]
                 simp)
          · obtain rfl := Except.ok.inj h
            intro c hc hm
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hc
            refine ⟨r, cl, rfl, hv, ?_⟩
            split_ifs at hm ⊢ with h1
            all_goals first
              | (dsimp only; done)
              | (simp only [Marked, Option.isSome_none, Bool.false_eq_true, ne_eq,
                  not_true_eq_false, decide_eq_true_eq, false_or] at hm
                 simp only [decide_eq_true_eq] at hj
                 show slot _ _ _ = slot _ _ _
                 congr 1
                 omega)
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc hm
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                refine ⟨r, cl, rfl, hv, ?_⟩
                split_ifs at hm ⊢ with h1 h2
                all_goals first
                  | (exfalso; simp [Marked] at hm; done)
                  | (dsimp only; done)

/-- **The offset of an uncut copy of the root row is `0`**, given the boundary condition of its
parent. -/
theorem childItems_offset {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) (hB : BoundaryOK ctx (d + 2) it)
    (hoff : it.clean.isSome → it.cutBottom = false → it.offset = 0) :
    ∀ c ∈ cs, c.clean.isSome → c.cutBottom = false → c.offset = 0 := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          intro c hc _ _
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          rfl
      · split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            intro c hc _ _
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            split_ifs <;> rfl
          · obtain rfl := Except.ok.inj h
            intro c hc _ _
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            split_ifs <;> rfl
        · rename_i C hclean
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · rename_i hchk
                obtain rfl := Except.ok.inj h
                intro c hc hcl hcut
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                split_ifs at hcl hcut ⊢ with h1 h2
                all_goals first
                  | (exfalso; simp at hcut; done)
                  | (dsimp only; done)
                  | (simp only [decide_eq_false_iff_not, not_lt] at hcut
                     have hcutp : it.cutBottom = false := by simpa using h1
                     have ho := hoff (by simp [hclean]) hcutp
                     obtain ⟨b, hb, hle⟩ := hB (by simp [hclean]) hcutp
                     dsimp only
                     rw [hb]
                     simp only [ho, Nat.cast_zero, add_zero]
                     omega)

/-- A `Run` remembers the value it found. -/
theorem run_self {ε α : Type} {x : Except ε α} {P : α → Prop} (h : Run x P) :
    Run x (fun a => x = .ok a ∧ P a) := by
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, ha, ha, hp⟩

/-- **`childItems` succeeds** on an item with the invariants: every copied root row passed its
ascension test, a marked item lies in a region where `x` ascends, an uncut copy of the root row
has offset `0`, and the boundary condition holds. -/
theorem childItems_run {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    (hx : ctx.rootColumn < ctx.x) {d : Nat} {it : Item} (hasc : ItemRootAsc ctx it)
    (hmark : Marked it → ascends ctx (topIn ctx.source ctx.rootColumn (d + 2) it.source) = .ok true)
    (hoff : it.clean.isSome → it.cutBottom = false → it.offset = 0)
    (hB : BoundaryOK ctx (d + 2) it) :
    Run (childItems ctx (d + 2) it) (fun _ => True) := by
  have hV := build_valid_of_success hb
  unfold childItems
  dsimp only
  split
  · exact run_pure trivial
  · rename_i aCell _
    refine run_bind (run_self (ascends_run hV _)) ?_
    rintro asc ⟨hasc', -⟩
    by_cases hv : asc = true
    · subst hv
      rw [if_neg (by simp)]
      cases hcl : it.clean with
      | none =>
        dsimp only
        split
        · exact run_pure trivial
        · exact run_pure trivial
      | some C =>
        dsimp only
        obtain ⟨hAC, hroot⟩ := hasc C hcl
        obtain ⟨csRef, cs, hnode, g, hg, hgc⟩ := cleanSource hb hAC hroot hx
        rw [hnode]
        refine run_bind (Q := fun p => p = (csRef, cs)) (run_pure rfl) ?_
        intro p hp
        subst hp
        dsimp only
        obtain ⟨hcr, hc1, hccell, hcrow⟩ := Classification.nodeAt_spec hnode
        simp only at hcr hc1 hccell hcrow
        refine run_bind (generations_run hV (ctx.x + 1) csRef cs 0 hccell
          (Or.inr ⟨g, hg, by omega⟩) hcrow (by omega)) ?_
        intro gen _
        rw [if_neg]
        · exact run_pure trivial
        · rintro ⟨hcut, hbad⟩
          have hcut' : it.cutBottom = false := by simpa using hcut
          obtain ⟨b, hbt, _⟩ := hB (by simp [hcl]) hcut'
          have ho := hoff (by simp [hcl]) hcut'
          rw [hbt] at hbad
          simp [ho] at hbad
    · have hf : asc = false := by simpa using hv
      subst hf
      rw [if_pos (by simp)]
      rw [if_neg]
      · exact run_pure trivial
      · intro hm
        have := hmark hm
        rw [this] at hasc'
        cases hasc'

/-! ## Level one and the item tree -/

/-- The left endpoint of a real node of a column right of `0` exists. -/
theorem leftColumn_run {M : Mountain} (hV : MountainValid M) {r : Ref} {c : Cell}
    (hc : cell? M r = some c) (h1 : 1 ≤ r.index) (h0 : 0 < r.column) :
    Run (leftColumn c) (fun p => p < r.column) := by
  simp only [cell?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨col, hcol, hci⟩ := hc
  obtain ⟨hcs, hcol'⟩ := Array.getElem?_eq_some_iff.mp hcol
  have hCV := hV r.column hcs
  rw [hcol'] at hCV
  obtain ⟨l, hl⟩ := hCV.stored_exists _ c hci (by omega) h0
  refine ⟨l.column, ?_, (hCV.stored_valid _ c l hci hl).1⟩
  simp [leftColumn, liftE, Expansion.leftOf, hl, Except.mapError, bind, Except.bind, pure,
    Except.pure]

theorem levelOne_run {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    (hx : ctx.rootColumn < ctx.x) {it : Item} (hasc : ItemRootAsc ctx it) :
    Run (levelOne ctx it) (fun _ => True) := by
  have hV := build_valid_of_success hb
  unfold levelOne
  split
  · exact run_pure trivial
  · rename_i srcRef src hsrc
    obtain ⟨hsc, hs1, hscell, _⟩ := Classification.nodeAt_spec hsrc
    simp only at hsc hs1 hscell
    split
    · rename_i C hcl
      obtain ⟨hAC, hroot⟩ := hasc C hcl
      obtain ⟨csRef, cs, hnode, -⟩ := cleanSource hb hAC hroot hx
      rw [hnode]
      dsimp only
      obtain ⟨hcr, hc1, hccell, _⟩ := Classification.nodeAt_spec hnode
      simp only at hcr hc1 hccell
      exact run_bind (leftColumn_run hV hccell hc1 (by omega)) (fun _ _ => run_pure trivial)
    · split
      · exact run_pure trivial
      · exact run_bind (leftColumn_run hV hscell hs1 (by omega)) (fun _ _ => run_pure trivial)

theorem run_mapM {ε α β : Type} (f : α → Except ε β) :
    ∀ l : List α, (∀ a ∈ l, Run (f a) (fun _ => True)) → Run (l.mapM f) (fun _ => True)
  | [], _ => run_pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact run_bind (h a List.mem_cons_self) (fun _ _ =>
      run_bind (run_mapM f l (fun b hb => h b (List.mem_cons_of_mem _ hb)))
        (fun _ _ => run_pure trivial))

/-- The items visited when the column `x` is copied below `τ`. -/
inductive InTree (ctx : Context) (τ : Row) : Nat → Item → Prop
  | root {d : Nat} {it : Item} : (d, it) ∈ lowerItems τ → InTree ctx τ d it
  | child {d : Nat} {it : Item} {cs : List Item} {c : Item} : InTree ctx τ (d + 2) it →
      childItems ctx (d + 2) it = .ok cs → c ∈ cs → InTree ctx τ (d + 1) c

/-- The invariant of the items. -/
def ItemInv (ctx : Context) (d : Nat) (it : Item) : Prop :=
  ItemRootAsc ctx it ∧
    (Marked it → ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true) ∧
    (it.clean.isSome → it.cutBottom = false → it.offset = 0)

theorem childItems_inv {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) (hI : ItemInv ctx (d + 2) it)
    (hB : BoundaryOK ctx (d + 2) it) : ∀ c ∈ cs, ItemInv ctx (d + 1) c := by
  intro c hc
  refine ⟨childItems_rootAsc h hI.1 c hc, ?_, childItems_offset h hB hI.2.2 c hc⟩
  intro hm
  obtain ⟨ρr, ρc, hρ, hasc, hsrc⟩ := childItems_marked h c hc hm
  rw [hsrc, topIn_slot hρ]
  exact hasc

/-- **The items below `τ` succeed**, given the boundary condition on the visited items. -/
theorem runItem_run {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    (hx : ctx.rootColumn < ctx.x) (τ : Row)
    (hBnd : ∀ d it, InTree ctx τ (d + 2) it → BoundaryOK ctx (d + 2) it) :
    ∀ d it, InTree ctx τ d it → ItemInv ctx d it → Run (runItem ctx d it) (fun _ => True)
  | 0, _, _, _ => run_pure trivial
  | 1, it, _, hI => by
    simp only [runItem]
    exact levelOne_run hb hx hI.1
  | d + 2, it, hT, hI => by
    simp only [runItem]
    refine run_bind (run_self (childItems_run hb hx hI.1 hI.2.1 hI.2.2 (hBnd d it hT))) ?_
    rintro cs ⟨hcs, -⟩
    refine run_bind (run_mapM _ cs fun c hc => ?_) (fun _ _ => run_pure trivial)
    exact runItem_run hb hx τ hBnd (d + 1) c (InTree.child hT hcs hc)
      (childItems_inv hcs hI (hBnd d it hT) c hc)

/-- The first items satisfy the invariant. -/
theorem lowerItems_inv (ctx : Context) (τ : Row) : ∀ p ∈ lowerItems τ, ItemInv ctx p.1 p.2 := by
  intro p hp
  simp only [lowerItems, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at hp
  obtain ⟨k, _, j, _, rfl⟩ := hp
  exact ⟨fun C hC => by simp at hC, fun hm => by simp [Marked] at hm, fun h => by simp at h⟩

/-! ## Uncut items over the root column keep their region (`T = S`) -/

/-- An uncut item whose source region holds a node of the root column has target equal to its
source. -/
def SameTS (ctx : Context) (d : Nat) (it : Item) : Prop :=
  it.cutBottom = false → topIn ctx.source ctx.rootColumn d it.source ≠ none →
    it.target = it.source

theorem childItems_same {ctx : Context} (hV : MountainValid ctx.source) {d : Nat} {it : Item}
    {cs : List Item} (h : childItems ctx (d + 2) it = .ok cs) (hI : SameTS ctx (d + 2) it) :
    ∀ c ∈ cs, SameTS ctx (d + 1) c := by
  have habove := fun {r : Ref} {cl : Cell} (hρ : topIn ctx.source ctx.rootColumn (d + 2) it.source
      = some (r, cl)) {σ : Nat} (hσ : height (d + 2) (official cl.row) < σ) =>
    Classification.Proofs.CopyShape.MHProof.topIn_slot_above hV hρ hσ
  have hnone := fun (h0 : topIn ctx.source ctx.rootColumn (d + 2) it.source = none) (k : Nat) =>
    Classification.Proofs.ChainCorr.LegJump.RowFix.topIn_slot_none_of_none h0 k
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  generalize hrhoEq : topIn ctx.source ctx.rootColumn (d + 2) it.source = rho at h hnone
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · rename_i v hv
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · rename_i hunm
          obtain rfl := Except.ok.inj h
          intro c hc _ hne
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          have hcut : it.cutBottom = false := by simp at hunm; simpa using hunm.2.2
          cases rho with
          | none => exact absurd (hnone rfl j) hne
          | some ρ =>
            have := hI hcut (by rw [hrhoEq]; simp)
            simp only [this]
      · rename_i hasc
        have hvt : v = true := by simpa using hasc
        subst hvt
        obtain ⟨r, cl, rfl⟩ : ∃ r cl, rho = some (r, cl) := by
          cases rho with
          | none => simp [ascends, pure, Except.pure] at hv
          | some p => exact ⟨p.1, p.2, rfl⟩
        have hH : heightOf (d + 2) (some (r, cl)) = height (d + 2) (official cl.row) := rfl
        simp only [hH] at h
        have hTS : it.cutBottom = false → it.target = it.source :=
          fun hc => hI hc (by rw [hrhoEq]; simp)
        split at h
        · split at h
          · rename_i _ hcut0
            have hcut : it.cutBottom = false := by simpa using hcut0
            obtain rfl := Except.ok.inj h
            intro c hc hcc hne
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            have hT := hTS hcut
            generalize hL : ((heightOf (d + 2) (topIn ctx.source ctx.lastColumn (d + 2) it.source) :
              Int) - (height (d + 2) (official cl.row) : Int)) * (ctx.block : Int) = L at hcc hne ⊢
            have hE0 : (0 : Int) ≤ (if d + 2 = 2 then 1 else 0 : Int) := by split <;> omega
            generalize hE : (if d + 2 = 2 then 1 else 0 : Int) = E at hcc hne hE0 ⊢
            by_cases hj1 : j < height (d + 2) (official cl.row)
            · rw [if_pos hj1]; dsimp only; rw [hT]
            · rw [if_neg hj1] at hcc hne ⊢
              by_cases hj2 : (j : Int) < (height (d + 2) (official cl.row) : Int) + L + E
              · rw [if_pos hj2] at hcc hne ⊢
                dsimp only at hcc ⊢
                simp only [decide_eq_false_iff_not, not_lt] at hcc
                have hjh : j = height (d + 2) (official cl.row) := by omega
                rw [hjh, hT]
              · rw [if_neg hj2] at hcc hne ⊢
                dsimp only at hcc hne ⊢
                have hnn : 0 ≤ (j : Int) - L := by omega
                have hcast : (((j : Int) - L).toNat : Int) = (j : Int) - L := Int.toNat_of_nonneg hnn
                by_cases hb0 : ctx.block = 0
                · have hL0 : L = 0 := by rw [← hL, hb0]; simp
                  subst hL0
                  have : ((j : Int) - 0).toNat = j := by simp
                  rw [this, hT]
                · exfalso
                  have hk : ((j : Int) - L).toNat ≤ height (d + 2) (official cl.row) := by
                    by_contra hgt
                    exact hne (habove hrhoEq (by omega))
                  simp only [decide_eq_false_iff_not, not_and] at hcc
                  have := hcc hb0
                  omega
          · obtain rfl := Except.ok.inj h
            intro c hc hcc hne
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hc
            simp only [decide_eq_true_eq] at hj
            have hE0 : (0 : Int) ≤ (if d + 2 = 2 then 1 else 0 : Int) := by split <;> omega
            generalize hE : (if d + 2 = 2 then 1 else 0 : Int) = E at hcc hne hE0 ⊢
            by_cases hj1 : (j : Int) < (heightOf (d + 2) (topIn ctx.result ctx.boundary (d + 2)
                it.target) : Int) + (height (d + 2) (official cl.row) : Int) + E
            · rw [if_pos hj1] at hcc; dsimp only at hcc; cases hcc
            · rw [if_neg hj1] at hcc hne
              dsimp only at hcc hne
              simp only [decide_eq_false_iff_not] at hcc
              exfalso
              exact hne (habove hrhoEq (by omega))
        · rename_i C hclean
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc hcc hne
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                by_cases hcb : it.cutBottom = true
                · rw [if_pos hcb] at hcc; dsimp only at hcc; cases hcc
                · rw [if_neg hcb] at hcc hne ⊢
                  have hT := hTS (by simpa using hcb)
                  by_cases hj : j < height (d + 2) (official cl.row)
                  · rw [if_pos hj]; dsimp only; rw [hT]
                  · rw [if_neg hj] at hcc ⊢
                    dsimp only at hcc ⊢
                    simp only [decide_eq_false_iff_not, not_lt] at hcc
                    have hjh : j = height (d + 2) (official cl.row) := by omega
                    rw [hjh, hT]

end WyPto.Total
