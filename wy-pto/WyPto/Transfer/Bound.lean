import WyPto.Total.Frames

/-!
# A fixed witness for (UD)

The positive weak expansions of a bumped prefix form a chain of prefixes. Each
block adds at least one column. Once the expansion is as long as the word being
tested, further blocks cannot change the result of the comparison.
-/

namespace WyPto.Chain

open OmegaY.Expansion.Dynamics (Expr Lex next next_run next_prefix)

/-- Extending the longer word cannot repair a strict lexicographic deficit. -/
theorem lex_extend_of_length {a b c : List Nat} (hab : List.Lex (· < ·) a b)
    (hlen : b.length ≤ a.length) (hac : a <+: c) : List.Lex (· < ·) c b := by
  obtain ⟨t, rfl⟩ := hac
  induction hab with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hlen))

/-- For any legal source, checking one sufficiently long expansion suffices. -/
theorem reaches_iff_next {v u : Expr} {m : Nat} (hlen : u.val.length ≤ (next v m).val.length) :
    (∃ n, ¬ Lex (next v n) u) ↔ ¬ Lex (next v m) u := by
  refine ⟨?_, fun h => ⟨m, h⟩⟩
  rintro ⟨n, hn⟩ h
  rcases le_total n m with hnm | hmn
  · exact not_lex_chain (not_lex_of_prefix (next_prefix v hnm)) hn h
  · exact hn (lex_extend_of_length h hlen (next_prefix v hmn))

/-- The legal prefix ending in the incremented entry at position `y`. -/
def bumpAt (u : Expr) (y : Nat) (h₁ : 1 ≤ y) (hy : y < u.val.length) : Expr :=
  ⟨u.val.take y ++ [u.val[y] + 1], legal_stepW u.property h₁ hy⟩

theorem bumpAt_next {u : Expr} {y m : Nat} (h₁ : 1 ≤ y) (hy : y < u.val.length)
    (hm : 0 < m) :
    let e := next (bumpAt u y h₁ hy) m
    u.val.take (y + 1) <+: e.val ∧ y + m ≤ e.val.length := by
  let v := bumpAt u y h₁ hy
  have hv : v.val = u.val.take y ++ [u.val[y] + 1] := rfl
  have hpos := OmegaY.Official.Reconstruction.legal_pos u.property _ (List.getElem_mem hy)
  have hl : 1 < u.val[y] + 1 := by omega
  have hp := prefix_of_next v hv hl hm
  rw [Nat.add_sub_cancel, ← List.take_succ_eq_append_getElem hy] at hp
  refine ⟨hp, ?_⟩
  obtain ⟨p⟩ := exists_preparation hv hl
  have hrun := next_run v m
  rw [hv] at hrun
  have hroot := p.root_before_last
  have hlen := p.expand_length hl hm hrun
  have hwidth := Nat.le_mul_of_pos_right m
    (show 0 < (u.val.take y).length - p.root.column by omega)
  change y + m ≤ (next v m).val.length
  rw [hlen, List.length_take, min_eq_left hy.le]
  simpa [List.length_take, min_eq_left hy.le] using hwidth

/-- For (UD) at `y`, use exactly `|u| - y` copies, independently of the root.
The same number works after shifting both the length and the position by `w`. -/
theorem udat_iff_bounded {u : Expr} {y : Nat} (h₁ : 1 ≤ y) (hy : y + 1 < u.val.length) :
    UDat u y ↔ ¬ Lex (next (bumpAt u y h₁ (Nat.lt_of_succ_lt hy)) (u.val.length - y)) u := by
  have hlen := (bumpAt_next (u := u) (m := u.val.length - y) h₁
    (by omega) (by omega)).2
  rw [← reaches_iff_next (by omega : u.val.length ≤
    (next (bumpAt u y h₁ (Nat.lt_of_succ_lt hy)) (u.val.length - y)).val.length)]
  refine ⟨fun h => h hy _ rfl, ?_⟩
  intro h _ v hv
  have : v = bumpAt u y h₁ (Nat.lt_of_succ_lt hy) := Subtype.ext hv
  rwa [this]

end WyPto.Chain

#print axioms WyPto.Chain.udat_iff_bounded
