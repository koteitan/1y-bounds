import WyPto.Transfer.WeakCandidates
import WyPto.Total.Decrement

/-!
# Reconstructing the marker cells from rows and parent columns

For a real cell in a canonical column the parent index is determined by
the stored row and the parent column. In particular this also covers old
parents kept fixed by the weak copier. The implicit bottom edge is handled
separately.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon

/-- Code zero is reserved for the phantom. An implicit edge is valid only
at official row zero, where it points to the preceding column. -/
def emitCode (ctx : Context) (e : Emit) : Nat :=
  match e.leftColumn with
  | none => if e.row = 0 then ctx.result.size else 0
  | some p => shiftParent ctx.rootColumn (ctx.width * ctx.block) p + 1

/-- Two comparisons of lists of numbers, including the initial phantom. -/
def Matches (ctx : Context) (es : List Emit) (c : Column) : Prop :=
  0 :: es.map (fun e => stored e.row) = c.toList.map Cell.row ∧
  0 :: es.map (emitCode ctx) = parents c

variable {A : Mountain} {out : List Nat} {X : Nat} {ctx : Context} {c : Column}

private theorem cellOfEmit_eq (hb : build out = .ok A) (hc : A[X]? = some c)
    (hx : 0 < X) (hr : ctx.result = A.extract 0 X)
    {e : Emit} {i : Nat} {x : Cell} (hi : c[i+1]? = some x)
    (hrow : stored e.row = x.row) (hcode : emitCode ctx e = parentNumber id (RL x)) :
    cellOfEmit ctx e = .ok (blank x) := by
  obtain ⟨hX, he⟩ := Array.getElem?_eq_some_iff.mp hc
  subst c
  have hv := build_valid_of_success hb
  have cv := hv X hX
  obtain ⟨a, ha⟩ := cv.stored_exists _ _ hi (by omega) hx
  have hlt := (cv.stored_valid _ _ _ hi ha).1
  simp only [parentNumber, RL, ha, id_eq] at hcode
  have hsz : ctx.result.size = X := by simp [hr, min_eq_left hX.le]
  cases hl : e.leftColumn with
  | none =>
    simp only [emitCode, hl, hsz] at hcode
    have hz : e.row = 0 := by split at hcode <;> first | assumption | omega
    rw [hz, stored_zero] at hrow
    have hn : 1 < A[X].size := cv.size_ge_two
    have h1 := Array.getElem?_eq_getElem hn
    have he : i = 0 := by
      by_contra h
      have hlt := cv.rows_strict _ _ _ _ h1 hi (by omega)
      rw [cv.bottom_row _ h1, ← hrow] at hlt
      exact lt_irrefl _ hlt
    subst i
    obtain ⟨bottom, hbot, hleft⟩ := build_bottom_legs hb X hX
    rw [hi] at hbot
    cases Option.some.inj hbot
    simp only [if_neg hx.ne'] at hleft
    simp [cellOfEmit, hl, hz, stored_zero, blank, ← hrow, hleft, hsz, pure, Except.pure]
  | some p =>
    simp only [emitCode, hl, Nat.succ.injEq] at hcode
    have hpre : ctx.result[a.column]? = A[a.column]? := by
      simp [hr, hlt, hlt.trans hX]
    obtain ⟨r, hr'⟩ := Expansion.below_positive_total hv (hlt.trans hX) (Total.stored_pos e.row)
    rw [hrow] at hr'
    have hread : Reserve.cell? A ⟨X,i+1⟩ = some x := by
      simp only [Reserve.cell?, hc, Option.bind_eq_bind, Option.bind_some, hi]
    have he := Total.below_eq_left hb (by omega) hread ha rfl hr'
    have hbelow : Expansion.below ctx.result a.column (stored e.row) = .ok a := by
      rw [below_congr hpre, hrow, hr', he]
    unfold shiftParent at hcode
    rw [hrow] at hbelow
    simp only [cellOfEmit, hl, hcode, liftE, hbelow, Except.mapError, bind, Except.bind,
      pure, Except.pure, blank, ha, hrow]

private theorem mapM_at {xs : List Emit} {ys : List Cell}
    (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) e x, xs[i]? = some e → ys[i]? = some x →
      cellOfEmit ctx e = .ok (blank x)) :
    xs.mapM (cellOfEmit ctx) = .ok (ys.map blank) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; rfl
  | cons e es ih =>
    cases ys with
    | nil => simp at hlen
    | cons x xs =>
      rw [List.mapM_cons, h 0 e x rfl rfl, ih (ys := xs) (by simpa using hlen)
        (fun i => h (i+1))]
      rfl

/-- Ordered rows, nonemptiness and the entire assembled list follow from
the two comparisons, with no assumption on the parent indices. -/
theorem Matches.cells {es : List Emit} (h : Matches ctx es c)
    (hb : build out = .ok A) (hc : A[X]? = some c)
    (hx : 0 < X) (hr : ctx.result = A.extract 0 X) :
    es ≠ [] ∧ es.Pairwise (fun e e' => e.row < e'.row) ∧
      es.mapM (cellOfEmit ctx) = .ok (c.toList.tail.map blank) ∧
      c.toList.map blank = phantom :: c.toList.tail.map blank := by
  have cv : ColumnValid A X c := by
    obtain ⟨hX, he⟩ := Array.getElem?_eq_some_iff.mp hc
    subst c
    exact build_valid_of_success hb X hX
  have hs := cv.size_ge_two
  have hlen := congrArg List.length h.1
  simp only [List.length_cons, List.length_map, Array.length_toList] at hlen
  refine ⟨fun he => by simp [he] at hlen; omega, ?_, ?_, ?_⟩
  · have hsrt : (c.toList.map Cell.row).Pairwise (· < ·) := by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [Array.length_toList] at hi hj
      simp only [Array.getElem_toList]
      exact cv.rows_strict _ _ _ _ (Array.getElem?_eq_getElem hi)
        (Array.getElem?_eq_getElem hj) hij
    rw [← h.1] at hsrt
    have he := List.pairwise_map.mp hsrt.of_cons
    have hmono : StrictMono stored := fun _ _ h => stored_strictMono h
    exact he.imp (fun he' => hmono.lt_iff_lt.mp he')
  · apply mapM_at (by simp; omega)
    intro i e x he hx'
    rw [List.getElem?_tail, Array.getElem?_toList] at hx'
    apply cellOfEmit_eq hb hc hx hr hx'
    · have hm := congrArg (fun xs => xs[i+1]?) h.1
      simpa [he, hx'] using hm
    · have hm := congrArg (fun xs => xs[i+1]?) h.2
      simpa [parents, he, hx'] using hm
  · have hp : c.toList[0]? = some phantom := by simpa using cv.phantom
    generalize c.toList = xs at hp ⊢
    cases xs with
    | nil => cases hp
    | cons x xs =>
      have he : x = phantom := Option.some.inj hp
      subst x
      rfl

end WyPto.Cmp

#print axioms WyPto.Cmp.Matches.cells
