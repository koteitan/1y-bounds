import WyPto.Cmp.Mono
import WyPto.Cmp.EmitCompose
import WyPto.Official.Classification.KeyWitness
import WyPto.Official.Recon.RootCut
import WyPto.Official.Recon.JumpLawAscend

/-!
# The marker oracles against the official ones (notes/10-kk.md §3)

* (M1) If the marker rule lets a column ascend, so does the official rule (`mkAscends_imp`).
* (M2) On a canonical source mountain, the in-row parent `P(x, C)` lies in a column not right of
  the stored left endpoint `π(x, C)` (`parent_column_le_left`): the parent search of the node above
  `(x, C)` starts in the column of `π(x, C)` and moves left (07-psi (V4), Lemma 10.6).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official

/-! ## (M1) -/

theorem mkAscends_imp {ctx : Context} {rho : Option (Ref × Cell)}
    (h : mkAscends ctx rho = .ok true) : ascends ctx rho = .ok true := by
  unfold mkAscends at h
  cases ha : ascends ctx rho with
  | error e => rw [ha] at h; cases h
  | ok b =>
    cases b with
    | false => rw [ha] at h; simp at h; cases h
    | true => rfl

/-! ## (M2) -/

/-- The first candidate of a search is in the column of the stored left endpoint. -/
theorem nextCandidate_column_eq {M : Mountain} {a b : Ref} {ca : Cell} {l : Ref}
    (h : nextCandidate M a = .ok b) (ha : cellAt M a = .ok ca) (hl : ca.left = some l) :
    b.column = l.column := by
  unfold nextCandidate at h
  rw [ha] at h
  by_cases hlt : l.column < a.column
  · have hNot : ¬ a.column ≤ l.column := by omega
    cases hp : cellAt M l with
    | error e => simp [hl, hNot, hp] at h
    | ok lc =>
      cases hcol : M[l.column]? with
      | none => simp [hl, hNot, hp, hcol] at h
      | some column =>
        have hb : (⟨l.column, climb ca.row l.index
            (column.toList.drop (l.index + 1))⟩ : Ref) = b := by
          simpa [hl, hNot, hp, hcol] using h
        rw [← hb]
  · have hle : a.column ≤ l.column := by omega
    simp [hl, hle] at h

/-- **The found parent is not right of the stored left endpoint.** -/
theorem firstSmaller_column_le_left {M : Mountain} {th : Nat} {a p : Ref} {ca : Cell} {l : Ref}
    (h : FirstSmaller M th a p) (ha : cellAt M a = .ok ca) (hl : ca.left = some l) :
    p.column ≤ l.column := by
  cases h with
  | hit hNext _ _ _ => exact le_of_eq (nextCandidate_column_eq hNext ha hl)
  | @skip _ next _ _ hNext _ _ hRest =>
    have h1 := nextCandidate_column_eq hNext ha hl
    have h2 := (firstSmaller_transGen hRest)
    have h3 : p.column < next.column := by
      clear hRest
      induction h2 with
      | single hs => exact nextCandidate_column_lt hs
      | tail _ hs ih => exact Nat.lt_trans (nextCandidate_column_lt hs) ih
    omega

/-- **(M2) on a built mountain.** If the node above `(c, i)` has left endpoint `p` (its parent),
then `p` is not right of the stored left endpoint `l` of `(c, i)`, for `i ≥ 1`. -/
theorem parent_column_le_left {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {c i : Nat} {child upper : Cell} {p l : Ref} (hc : c < M.size)
    (hchild : M[c][i]? = some child) (hupper : M[c][i + 1]? = some upper) (hi : 0 < i)
    (hp : upper.left = some p) (hl : child.left = some l) : p.column ≤ l.column := by
  obtain ⟨_, pr, parent, _, hFind, _, _, _, hleft⟩ := build_steps hb c hc i child upper hchild hupper hi
  rw [hleft, Option.some.injEq] at hp
  subst hp
  have hcell : cellAt M ⟨c, i⟩ = .ok child := by
    simp [cellAt, Array.getElem?_eq_getElem hc, hchild]
  exact firstSmaller_column_le_left ((findParent_iff hcell).mp hFind) hcell hl

/-- **(M2) as oracle values.** On a canonical source mountain, at a real node `r` of the source, the
marker left column `col P(r)` is at most the official one `col π(r)`. -/
theorem mkCleanLeft_le {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {r : Ref} {cs : Cell} (hr : 1 ≤ r.index) (hcs : Reserve.cell? ctx.source r = some cs)
    {a b : Nat} (ha : mkCleanLeft ctx r = .ok a) (hl : leftColumn cs = .ok b) : a ≤ b := by
  obtain ⟨l, hlcs, rfl⟩ := Classification.leftColumn_ok hl
  unfold mkCleanLeft at ha
  cases hw : Expansion.weakParent ctx.source r with
  | error e => simp [hw, liftE, Except.mapError, bind, Except.bind] at ha
  | ok o =>
    cases o with
    | none => simp [hw, liftE, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at ha
    | some p =>
      have hpa : p.column = a := by
        simpa [hw, liftE, Except.mapError, bind, Except.bind, pure, Except.pure] using ha
      subst hpa
      -- unfold the weak parent: `p` is the left endpoint of the node above `r`
      unfold Expansion.weakParent at hw
      cases hcol : Expansion.columnAt ctx.source r.column with
      | error e => simp [hcol, bind, Except.bind] at hw
      | ok column =>
        have hcM : ctx.source[r.column]? = some column := by
          unfold Expansion.columnAt at hcol
          split at hcol
          · rename_i res hres; cases hcol; exact hres
          · cases hcol
        have hc : r.column < ctx.source.size := by
          rcases Array.getElem?_eq_some_iff.mp hcM with ⟨h, _⟩; exact h
        have hcol' : ctx.source[r.column] = column := by
          rw [Array.getElem?_eq_getElem hc] at hcM; exact Option.some.inj hcM
        have hchild : ctx.source[r.column][r.index]? = some cs := by
          simp [Reserve.cell?, Array.getElem?_eq_getElem hc] at hcs
          rw [hcs]
        cases hlk : Expansion.lookup ctx.source r with
        | error e => simp [hcol, hlk, bind, Except.bind] at hw
        | ok cell =>
          cases hup : column[r.index + 1]? with
          | none => simp [hcol, hlk, hup, bind, Except.bind, pure, Except.pure] at hw
          | some upper =>
            cases hlu : upper.left with
            | none => simp [hcol, hlk, hup, hlu, Expansion.leftOf, bind, Except.bind] at hw
            | some q =>
              have hq : q = p := by
                by_contra hne
                simp only [hcol, hlk, hup, Expansion.leftOf, hlu, bind, Except.bind] at hw
                split at hw
                · cases hw
                · split at hw
                  · cases hw
                  · rename_i pc _
                    split at hw
                    · cases hw
                    · simp [pure, Except.pure] at hw; exact hne hw
              subst hq
              have hupper : ctx.source[r.column][r.index + 1]? = some upper := by
                rw [hcol']; exact hup
              exact parent_column_le_left hb hc hchild hupper (by omega) hlu hlcs

/-! ## (M3) -/

/-- `climb` stops at the end of the first run of cells with rows at most the ceiling. -/
theorem climb_eq (ceiling : Row) : ∀ (l : List Cell) (idx n : Nat),
    (∀ k : Nat, k < n → ∃ h : k < l.length, (l[k]'h).row ≤ ceiling) →
    (∀ h : n < l.length, ¬ (l[n]'h).row ≤ ceiling) →
    climb ceiling idx l = idx + n
  | [], idx, n, hle, _ => by
      cases n with
      | zero => simp [climb]
      | succ n => obtain ⟨h, _⟩ := hle 0 (by omega); simp at h
  | next :: rest, idx, n, hle, hgt => by
      cases n with
      | zero =>
        have := hgt (by simp)
        simp only [List.getElem_cons_zero] at this
        simp [climb, this]
      | succ n =>
        obtain ⟨_, h0⟩ := hle 0 (by omega)
        simp only [List.getElem_cons_zero] at h0
        simp only [climb, if_pos h0]
        rw [climb_eq ceiling rest (idx + 1) n ?_ ?_]
        · omega
        · intro k hk
          obtain ⟨h, h'⟩ := hle (k + 1) (by omega)
          exact ⟨by simp at h; omega, by simpa using h'⟩
        · intro h
          have := hgt (by simp; omega)
          simpa using this

/-- **The `Q` step stays in a row.** On a valid mountain, the `Q` step from a node `q` lands on the
node of the column of its left endpoint with the same stored row as `q`, when there is one
(06-k1 Lemma 3.3, generalized in 10-kk Lemma 10.4). -/
theorem nextCandidate_same_row {M : Mountain} (hV : MountainValid M)
    {q : Ref} {cq : Cell} (hq : cellAt M q = .ok cq) {l : Ref} (hl : cq.left = some l)
    {r : Ref} {cr : Cell} (hr : cellAt M r = .ok cr) (hrc : r.column = l.column)
    (hrow : cr.row = cq.row) : nextCandidate M q = .ok r := by
  obtain ⟨colq, hcq, hcq'⟩ := cellAt_ok_iff.mp hq
  have hqs : q.column < M.size := (Array.getElem?_eq_some_iff.mp hcq).1
  have hVq := hV q.column hqs
  have hcolq : M[q.column] = colq := by
    rw [Array.getElem?_eq_getElem hqs] at hcq; exact Option.some.inj hcq
  rw [hcolq] at hVq
  obtain ⟨hlt, lc, hlc, hlrow⟩ := hVq.stored_valid q.index cq l hcq' hl
  obtain ⟨colp, hcp, hcp'⟩ := cellAt_ok_iff.mp hlc
  obtain ⟨colr, hcr, hcr0⟩ := cellAt_ok_iff.mp hr
  rw [hrc, hcp] at hcr
  have hcpr : colp = colr := Option.some.inj hcr
  have hcr' : colp[r.index]? = some cr := hcpr ▸ hcr0
  have hps : l.column < M.size := (Array.getElem?_eq_some_iff.mp hcp).1
  have hVp := hV l.column hps
  have hcolp : M[l.column] = colp := by
    rw [Array.getElem?_eq_getElem hps] at hcp; exact Option.some.inj hcp
  rw [hcolp] at hVp
  have hri : r.index < colp.size := (Array.getElem?_eq_some_iff.mp hcr').1
  have hli : l.index ≤ r.index := by
    by_contra hne
    have h1 := hVp.rows_strict r.index l.index cr lc hcr' hcp' (by omega)
    rw [hrow] at h1
    exact absurd (lt_of_lt_of_le h1 hlrow) (lt_irrefl _)
  have hclimb : climb cq.row l.index (colp.toList.drop (l.index + 1)) = r.index := by
    rw [climb_eq cq.row (colp.toList.drop (l.index + 1)) l.index (r.index - l.index) ?_ ?_]
    · omega
    · intro k hk
      refine ⟨by simp; omega, ?_⟩
      simp only [List.getElem_drop, Array.getElem_toList]
      rcases Nat.lt_or_ge (l.index + 1 + k) r.index with h | h
      · have h2 := hVp.rows_strict _ _ _ _ (Array.getElem?_eq_getElem (by omega)) hcr' h
        rw [← hrow]; exact le_of_lt h2
      · have he : l.index + 1 + k = r.index := by omega
        have h3 : colp[l.index + 1 + k]? = some cr := by rw [he]; exact hcr'
        rw [Array.getElem?_eq_getElem (by omega)] at h3
        rw [Option.some.inj h3, hrow]
    · intro h
      simp only [List.length_drop, Array.length_toList] at h
      simp only [List.getElem_drop, Array.getElem_toList]
      have h4 := hVp.rows_strict _ _ _ _ hcr' (Array.getElem?_eq_getElem (by omega))
        (show r.index < l.index + 1 + (r.index - l.index) by omega)
      rw [hrow] at h4
      exact not_le.mpr h4
  have hNot : ¬ q.column ≤ l.column := by omega
  unfold nextCandidate
  rw [hq]
  simp only [hl, hlc, hcp, bind, Except.bind, pure, Except.pure]
  rw [hclimb, ← hrc]
  have hlt' : r.column < q.column := by omega
  simp [hlt']

theorem cellAt_of_cell? {M : Mountain} {r : Ref} {c : Cell} (h : Reserve.cell? M r = some c) :
    cellAt M r = .ok c := by
  apply cellAt_ok_iff.mpr
  unfold Reserve.cell? at h
  cases hcol : M[r.column]? with
  | none => simp [hcol] at h
  | some col => exact ⟨col, rfl, by simpa [hcol] using h⟩

/-- A weak parent is the left endpoint of the node above. -/
theorem weakParent_spec {M : Mountain} {r p : Ref}
    (h : Expansion.weakParent M r = .ok (some p)) :
    ∃ (column : Column) (upper : Cell), M[r.column]? = some column ∧
      column[r.index + 1]? = some upper ∧ upper.left = some p := by
  unfold Expansion.weakParent at h
  cases hcol : Expansion.columnAt M r.column with
  | error e => simp [hcol, bind, Except.bind] at h
  | ok column =>
    have hcM : M[r.column]? = some column := by
      unfold Expansion.columnAt at hcol
      split at hcol
      · rename_i res hres; cases hcol; exact hres
      · cases hcol
    cases hlk : Expansion.lookup M r with
    | error e => simp [hcol, hlk, bind, Except.bind] at h
    | ok cell =>
      cases hup : column[r.index + 1]? with
      | none => simp [hcol, hlk, hup, bind, Except.bind, pure, Except.pure] at h
      | some upper =>
        cases hlu : upper.left with
        | none => simp [hcol, hlk, hup, hlu, Expansion.leftOf, bind, Except.bind] at h
        | some q =>
          refine ⟨column, upper, hcM, hup, ?_⟩
          rw [hlu]
          congr 1
          by_contra hne
          simp only [hcol, hlk, hup, Expansion.leftOf, hlu, bind, Except.bind] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · simp [pure, Except.pure] at h; exact hne h

/-- On a built mountain, the weak parent of a real node is its found parent. -/
theorem weakParent_firstSmaller {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {r p : Ref} {c : Cell} (hr : cellAt M r = .ok c) (hr1 : 1 ≤ r.index)
    (h : Expansion.weakParent M r = .ok (some p)) : FirstSmaller M c.value r p := by
  obtain ⟨column, upper, hcM, hup, hlu⟩ := weakParent_spec h
  have hc : r.column < M.size := (Array.getElem?_eq_some_iff.mp hcM).1
  have hcol' : M[r.column] = column := by
    rw [Array.getElem?_eq_getElem hc] at hcM; exact Option.some.inj hcM
  obtain ⟨colr, hcr, hcr'⟩ := cellAt_ok_iff.mp hr
  rw [hcM] at hcr
  have hcc : column = colr := Option.some.inj hcr
  subst hcc
  obtain ⟨_, pr, _, _, hFind, _, _, _, hleft⟩ := build_steps hb r.column hc r.index c upper
    (by rw [hcol']; exact hcr') (by rw [hcol']; exact hup) (by omega)
  rw [hlu, Option.some.injEq] at hleft
  subst hleft
  exact (findParent_iff hr).mp hFind

/-- A node of the official generation chain in row `C` reached after `n` steps, the chain ending
with `go` steps. -/
def OffAt (M : Mountain) (cr : Nat) (C : Row) (go : Nat) (q : Ref) (cq : Cell) (n : Nat) : Prop :=
  nodeAt M q.column C = some (q, cq) ∧ ∃ fuel, generations M cr C fuel q cq n = .ok go

theorem OffAt.cell {M : Mountain} {cr : Nat} {C : Row} {go : Nat} {q : Ref} {cq : Cell} {n : Nat}
    (h : OffAt M cr C go q cq n) : cellAt M q = .ok cq ∧ 1 ≤ q.index ∧ official cq.row = C := by
  obtain ⟨_, h1, h2, h3⟩ := Classification.nodeAt_spec h.1
  exact ⟨cellAt_of_cell? h2, h1, h3⟩

theorem OffAt.stop {M : Mountain} {cr : Nat} {C : Row} {go : Nat} {q : Ref} {cq : Cell} {n : Nat}
    (h : OffAt M cr C go q cq n) (hq : q.column ≤ cr) : go = n := by
  obtain ⟨_, fuel, hg⟩ := h
  cases fuel with
  | zero => simp [generations, throw, throwThe, MonadExceptOf.throw] at hg
  | succ fuel =>
    simp only [generations, if_pos hq, pure, Except.pure, Except.ok.injEq] at hg
    exact hg.symm

/-- One step of the official chain. -/
theorem OffAt.step {M : Mountain} {cr : Nat} {C : Row} {go : Nat} {q : Ref} {cq : Cell} {n : Nat}
    (h : OffAt M cr C go q cq n) (hq : cr < q.column) :
    ∃ (l : Ref) (r : Ref) (c : Cell), cq.left = some l ∧ r.column = l.column ∧
      OffAt M cr C go r c (n + 1) := by
  obtain ⟨_, fuel, hg⟩ := h
  cases fuel with
  | zero => simp [generations, throw, throwThe, MonadExceptOf.throw] at hg
  | succ fuel =>
    have hNot : ¬ q.column ≤ cr := by omega
    simp only [generations, if_neg hNot] at hg
    cases hlc : leftColumn cq with
    | error e => simp [hlc, bind, Except.bind] at hg
    | ok pc =>
      obtain ⟨l, hl, rfl⟩ := Classification.leftColumn_ok hlc
      by_cases hlt : l.column < q.column
      · cases hn : nodeAt M l.column C with
        | none => simp [hlc, hlt, hn, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hg
        | some rc =>
          obtain ⟨r, c⟩ := rc
          simp only [hlc, hlt, hn, bind, Except.bind, not_true_eq_false, if_false] at hg
          obtain ⟨hrc, _, _, _⟩ := Classification.nodeAt_spec hn
          refine ⟨l, r, c, hl, hrc, ?_, fuel, hg⟩
          rw [hrc]; exact hn
      · simp [hlc, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hg

/-- **The parent search follows the official chain** (06-k1 Lemma 3.3 in row `C`). From a node of
the chain, the found parent is a later node of the chain, or lies at most at the root column after
the chain has taken at least one more step. -/
theorem firstSmaller_chain {M : Mountain} (hV : MountainValid M) {cr : Nat} {C : Row} {go : Nat}
    {th : Nat} {q p : Ref} (h : FirstSmaller M th q p) :
    ∀ {cq : Cell} {n : Nat}, OffAt M cr C go q cq n →
      (∃ (cp : Cell) (n' : Nat), n < n' ∧ OffAt M cr C go p cp n') ∨
      (p.column ≤ cr ∧ n ≤ go ∧ (cr < q.column → n + 1 ≤ go)) := by
  induction h with
  | @hit cur found cell hNext hCell _ _ =>
    intro cq n hoff
    by_cases hq : cr < cur.column
    · obtain ⟨l, r, c, hl, hrc, hoff'⟩ := hoff.step hq
      obtain ⟨hcq, _, hoq⟩ := hoff.cell
      obtain ⟨hc, _, hoc⟩ := hoff'.cell
      have hrow : c.row = cq.row := by
        have h1 := Classification.nodeAt_spec hoff.1
        have h2 := Classification.nodeAt_spec hoff'.1
        exact Recon.JumpLaw.official_inj_of_one_le
          (Recon.realNodes_row_one_le hV (List.mem_of_find?_eq_some hoff'.1))
          (Recon.realNodes_row_one_le hV (List.mem_of_find?_eq_some hoff.1)) (hoc.trans hoq.symm)
      have hr := nextCandidate_same_row hV hcq hl hc hrc hrow
      rw [hr] at hNext
      cases hNext
      exact Or.inl ⟨c, n + 1, by omega, hoff'⟩
    · have hgo := hoff.stop (by omega)
      have hlt := nextCandidate_column_lt hNext
      exact Or.inr ⟨by omega, by omega, fun h => absurd h hq⟩
  | @skip cur next found cell hNext hCell _ hRest ih =>
    intro cq n hoff
    by_cases hq : cr < cur.column
    · obtain ⟨l, r, c, hl, hrc, hoff'⟩ := hoff.step hq
      obtain ⟨hcq, _, hoq⟩ := hoff.cell
      obtain ⟨hc, _, hoc⟩ := hoff'.cell
      have hrow : c.row = cq.row := by
        exact Recon.JumpLaw.official_inj_of_one_le
          (Recon.realNodes_row_one_le hV (List.mem_of_find?_eq_some hoff'.1))
          (Recon.realNodes_row_one_le hV (List.mem_of_find?_eq_some hoff.1)) (hoc.trans hoq.symm)
      have hr := nextCandidate_same_row hV hcq hl hc hrc hrow
      rw [hr] at hNext
      cases hNext
      rcases ih hoff' with ⟨cp, n', hn', hp⟩ | ⟨hp, hgo, hgo'⟩
      · exact Or.inl ⟨cp, n', by omega, hp⟩
      · exact Or.inr ⟨hp, by omega, fun _ => by omega⟩
    · have hgo := hoff.stop (by omega)
      have h1 := nextCandidate_column_lt hNext
      have h2 : found.column < next.column := by
        have h3 := firstSmaller_transGen hRest
        clear hRest ih
        induction h3 with
        | single hs => exact nextCandidate_column_lt hs
        | tail _ hs ih => exact Nat.lt_trans (nextCandidate_column_lt hs) ih
      exact Or.inr ⟨by omega, by omega, fun h => absurd h hq⟩

/-- **(M3)** (10-kk Lemma 10.5 (iii)): the marker generation count is at most the official one. -/
theorem mkGenerations_le_of_offAt {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {cr : Nat} {C : Row} {go : Nat} :
    ∀ (fuel' : Nat) {q : Ref} {cq : Cell} {n m gm : Nat}, OffAt M cr C go q cq n → m ≤ n →
      mkGenerations M cr fuel' q m = .ok gm → gm ≤ go
  | 0, _, _, _, _, _, _, _, hmk => by
      simp [mkGenerations, throw, throwThe, MonadExceptOf.throw] at hmk
  | fuel' + 1, q, cq, n, m, gm, hoff, hmn, hmk => by
      have hV := build_valid_of_success hb
      by_cases hq : q.column ≤ cr
      · simp only [mkGenerations, if_pos hq, pure, Except.pure, Except.ok.injEq] at hmk
        have := hoff.stop hq
        omega
      · simp only [mkGenerations, if_neg hq] at hmk
        cases hw : Expansion.weakParent M q with
        | error e => simp [hw, liftE, Except.mapError, bind, Except.bind] at hmk
        | ok o =>
          cases o with
          | none => simp [hw, liftE, Except.mapError, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at hmk
          | some p =>
            simp only [hw, liftE, Except.mapError, bind, Except.bind] at hmk
            obtain ⟨hcq, hq1, _⟩ := hoff.cell
            have hfs := weakParent_firstSmaller hb hcq hq1 hw
            rcases firstSmaller_chain hV hfs hoff with ⟨cp, n', hn', hp⟩ | ⟨hp, _, hgo⟩
            · exact mkGenerations_le_of_offAt hb fuel' hp (by omega) hmk
            · have hgo' := hgo (by omega)
              cases fuel' with
              | zero => simp [mkGenerations, throw, throwThe, MonadExceptOf.throw] at hmk
              | succ f =>
                simp only [mkGenerations, if_pos hp, pure, Except.pure, Except.ok.injEq] at hmk
                omega

/-- **(M3) as oracle values.** -/
theorem mkGenerations_le {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {cr x : Nat} {C : Row} {q : Ref} {cq : Cell} (hx : nodeAt M x C = some (q, cq))
    {fuel fuel' gm go : Nat} (hoff : generations M cr C fuel q cq 0 = .ok go)
    (hmk : mkGenerations M cr fuel' q 0 = .ok gm) : gm ≤ go := by
  obtain ⟨hqx, _, _, _⟩ := Classification.nodeAt_spec hx
  have hoffAt : OffAt M cr C go q cq 0 := ⟨by rw [hqx]; exact hx, fuel, hoff⟩
  exact mkGenerations_le_of_offAt hb fuel' hoffAt (le_refl 0) hmk

/-! ## Level-1 items -/

theorem legColumn_lt {ctx : Context} {r r' : Row} {p q : Nat} (h : p < q) :
    Classification.legColumn ctx ⟨r, some p⟩ < Classification.legColumn ctx ⟨r', some q⟩ := by
  simp only [Classification.legColumn]
  split_ifs <;> omega

/-- **(M2) on emitted pairs** (10-kk Proposition 10.9, case (M2)): a level-1 item emits the same
pair under both rules, or the marker pair has the same row and a left column further left. -/
theorem levelOneO_emitLe {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {it : Item} {a b : List Emit} (ha : levelOneO mkOracles ctx it = .ok a)
    (hb' : levelOneO offOracles ctx it = .ok b) : EmitLe ctx a b := by
  unfold levelOneO at ha hb'
  cases hn : nodeAt ctx.source ctx.x it.source with
  | none =>
    simp only [hn, pure, Except.pure, Except.ok.injEq] at ha hb'
    exact Or.inl (ha.symm.trans hb')
  | some ps =>
    obtain ⟨_, src⟩ := ps
    cases hc : it.clean with
    | none =>
      simp only [hn, hc] at ha hb'
      rw [ha] at hb'
      exact Or.inl (Except.ok.inj hb')
    | some C =>
      cases hn2 : nodeAt ctx.source ctx.x C with
      | none =>
        simp [hn, hc, hn2, throw, throwThe, MonadExceptOf.throw] at ha
      | some cs2 =>
        obtain ⟨csRef, cs⟩ := cs2
        simp only [hn, hc, hn2, mkOracles, offOracles] at ha hb'
        by_cases hcut : it.cutBottom = true
        · simp only [hcut, if_true] at ha
          cases hm : mkCleanLeft ctx csRef with
          | error e => simp [hm, bind, Except.bind] at ha
          | ok am =>
            cases ho : leftColumn cs with
            | error e => simp [ho, bind, Except.bind] at hb'
            | ok bo =>
              simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ha
              simp only [ho, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb'
              subst ha hb'
              obtain ⟨_, hi1, hcs, _⟩ := Classification.nodeAt_spec hn2
              have hle := mkCleanLeft_le hb hi1 hcs hm ho
              rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · refine Or.inr ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), Or.inr ?_⟩
                exact ⟨_, _, rfl, rfl, Or.inr ⟨rfl, legColumn_lt hlt⟩⟩
              · exact Or.inl (by rw [heq])
        · have hf : it.cutBottom = false := by simpa using hcut
          simp only [hf, Bool.false_eq_true, if_false] at ha
          rw [ha] at hb'
          exact Or.inl (Except.ok.inj hb')

end WyPto.Cmp

#print axioms WyPto.Cmp.mkGenerations_le
#print axioms WyPto.Cmp.levelOneO_emitLe
