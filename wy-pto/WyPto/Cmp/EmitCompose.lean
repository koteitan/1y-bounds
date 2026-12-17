import WyPto.Cmp.EmitCmp

/-!
# Composing (E) over the items of a column (notes/10-kk.md, Proposition 10.9)

The emitted pairs of a column are the concatenation of the outputs of its items. If, item by item,
the marker output equals the official one or is (E)-smaller, and the rows of later marker outputs lie
above every row of earlier official outputs, then the whole marker list equals the official one or
is (E)-smaller (`flatten_emitLe`). A missing item counts as the empty output.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official

/-- Equal, or (E)-smaller. -/
def EmitLe (ctx : Context) (a b : List Emit) : Prop := a = b ∨ EmitLt ctx a b

theorem EmitLt.prepend {ctx : Context} {a b : List Emit} (h : EmitLt ctx a b) (p : List Emit) :
    EmitLt ctx (p ++ a) (p ++ b) := by
  obtain ⟨k, hpre, hk⟩ := h
  refine ⟨p.length + k, fun j hj => ?_, ?_⟩
  · by_cases hjp : j < p.length
    · rw [List.getElem?_append_left hjp, List.getElem?_append_left hjp]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      exact hpre _ (by omega)
  · simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hk

/-- **(E) survives appending**, when the marker continuation lies above every official row. -/
theorem EmitLt.append {ctx : Context} {a b : List Emit} (h : EmitLt ctx a b) (ra rb : List Emit)
    (habove : ∀ x ∈ ra.head?, ∀ y ∈ b, y.row < x.row) :
    EmitLt ctx (a ++ ra) (b ++ rb) := by
  obtain ⟨k, hpre, hk⟩ := h
  rcases hk with ⟨hak, y, hbk⟩ | ⟨x, y, hak, hbk, hxy⟩
  · -- the marker list ends at `k`
    have hka : a.length ≤ k := List.getElem?_eq_none_iff.mp hak
    have hkb : k < b.length := (List.getElem?_eq_some_iff.mp hbk).1
    have hka' : k = a.length := by
      by_contra hne
      have h1 := hpre a.length (by omega)
      rw [List.getElem?_eq_none (le_refl _), List.getElem?_eq_getElem (by omega)] at h1
      cases h1
    subst hka'
    refine ⟨a.length, fun j hj => ?_, ?_⟩
    · rw [List.getElem?_append_left hj, List.getElem?_append_left (by omega)]
      exact hpre j hj
    · rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_append_left hkb]
      cases hra : ra with
      | nil => exact Or.inl ⟨rfl, y, hbk⟩
      | cons x rest =>
        refine Or.inr ⟨x, y, rfl, hbk, Or.inl ?_⟩
        exact habove x (by simp [hra]) y (List.mem_of_getElem? hbk)
  · have hka : k < a.length := (List.getElem?_eq_some_iff.mp hak).1
    have hkb : k < b.length := (List.getElem?_eq_some_iff.mp hbk).1
    refine ⟨k, fun j hj => ?_, Or.inr ⟨x, y, ?_, ?_, hxy⟩⟩
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hpre j hj
    · rw [List.getElem?_append_left hka]; exact hak
    · rw [List.getElem?_append_left hkb]; exact hbk

theorem emitLt_nil {ctx : Context} {b : List Emit} (hb : b ≠ []) : EmitLt ctx [] b := by
  cases b with
  | nil => exact absurd rfl hb
  | cons y rest => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), Or.inl ⟨rfl, y, rfl⟩⟩

theorem emitLe_nil (ctx : Context) (b : List Emit) : EmitLe ctx [] b := by
  by_cases hb : b = []
  · exact Or.inl hb.symm
  · exact Or.inr (emitLt_nil hb)

/-- **Composition over items.** Item outputs `as[k]` (marker) and `bs[k]` (official), of the same
number, item by item equal or (E)-smaller, and every row of a later marker output above every row of
an earlier official output. -/
theorem flatten_emitLe {ctx : Context} :
    ∀ (as bs : List (List Emit)), as.length = bs.length →
      (∀ k (ha : k < as.length) (hb : k < bs.length), EmitLe ctx as[k] bs[k]) →
      (∀ k k' (hk : k < bs.length) (hk' : k' < as.length), k < k' →
        ∀ x ∈ as[k'], ∀ y ∈ bs[k], y.row < x.row) →
      EmitLe ctx as.flatten bs.flatten
  | [], [], _, _, _ => Or.inl rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hitem, habove => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrest := flatten_emitLe as bs hlen
        (fun k ha hb => by
          have h1 := hitem (k + 1) (by simp; omega) (by simp; omega)
          simp only [List.getElem_cons_succ] at h1
          exact h1)
        (fun k k' hk hk' hlt x hx y hy => by
          simpa using habove (k + 1) (k' + 1) (by simp; omega) (by simp; omega) (by omega) x
            (by simpa using hx) y (by simpa using hy))
      simp only [List.flatten_cons]
      rcases hitem 0 (by simp) (by simp) with h0 | h0
      · simp only [List.getElem_cons_zero] at h0
        subst h0
        rcases hrest with hr | hr
        · exact Or.inl (by rw [hr])
        · exact Or.inr (hr.prepend a)
      · simp only [List.getElem_cons_zero] at h0
        refine Or.inr (h0.append _ _ ?_)
        intro x hx y hy
        -- `x` is the first element of a later marker output
        obtain ⟨k', hk', hxk⟩ : ∃ k' : Nat, ∃ hk' : k' < as.length, x ∈ as[k'] := by
          have hmem := List.mem_of_mem_head? hx
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hmem
          obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hl
          exact ⟨k', hk', hxl⟩
        exact habove 0 (k' + 1) (by simp) (by simp; omega) (by omega) x (by simpa using hxk) y
          (by simpa using hy)

/-- **Pointwise comparison.** If the marker list is not longer, has the same rows position by
position, and at every differing position a left column further left, it is equal or (E)-smaller. -/
theorem emitLe_of_pointwise {ctx : Context} {A B : List Emit} (hlen : A.length ≤ B.length)
    (hrow : ∀ (s : Nat) (h1 : s < A.length) (h2 : s < B.length), A[s].row = B[s].row)
    (hleft : ∀ (s : Nat) (h1 : s < A.length) (h2 : s < B.length), A[s] ≠ B[s] →
      OmegaY.Official.Classification.legColumn ctx A[s] <
        OmegaY.Official.Classification.legColumn ctx B[s]) :
    EmitLe ctx A B := by
  classical
  by_cases hAB : A = B
  · exact Or.inl hAB
  · have hex : ∃ s : Nat, A[s]? ≠ B[s]? := by
      by_contra hn
      push Not at hn
      exact hAB (List.ext_getElem? hn)
    refine Or.inr ⟨Nat.find hex, fun j hj => ?_, ?_⟩
    · have := Nat.find_min hex hj
      push Not at this
      exact this
    · have hk := Nat.find_spec hex
      set k := Nat.find hex
      by_cases hkA : k < A.length
      · have hkB : k < B.length := by omega
        rw [List.getElem?_eq_getElem hkA, List.getElem?_eq_getElem hkB] at hk ⊢
        refine Or.inr ⟨A[k], B[k], rfl, rfl, Or.inr ⟨hrow k hkA hkB, hleft k hkA hkB ?_⟩⟩
        intro he; exact hk (by rw [he])
      · rw [List.getElem?_eq_none (by omega)] at hk ⊢
        by_cases hkB : k < B.length
        · exact Or.inl ⟨rfl, B[k], List.getElem?_eq_getElem hkB⟩
        · rw [List.getElem?_eq_none (by omega)] at hk
          exact absurd rfl hk

end WyPto.Cmp

#print axioms WyPto.Cmp.flatten_emitLe
#print axioms WyPto.Cmp.emitLe_of_pointwise
