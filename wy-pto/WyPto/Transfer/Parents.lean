import WyPto.Cmp.ColumnMono

/-!
# Comparing columns by parent columns alone (notes/10-kk.md, 10.15–10.17)

The extra cells after the image of node i have the parent column of node i+1.
Group these cells with i+1, so every group is nonempty. Its length may depend
on the source rows and endpoints up through i+1. No agreement about group
lengths is needed once the parent columns differ.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical

abbrev Endpoint := Row × Option Ref

/-- Encode absence separately from parent column zero. -/
def parentNumber (φ : Nat → Nat) (r : Endpoint) : Nat :=
  match r.2 with
  | none => 0
  | some p => φ p.column + 1

/-- The sequence of parent columns, starting with the phantom. -/
def parents (c : Column) : List Nat :=
  (c.toList.map RL).map (parentNumber id)

/-- One copy of each shifted parent number, preceded by the extra copies
determined by the source prefix ending in that node. -/
def repeatParents (φ : Nat → Nat) (extra : List Endpoint → Nat) :
    List Endpoint → List Nat
  | [] => []
  | r :: rs =>
    let n := parentNumber φ r
    n :: (List.replicate (extra [r]) n ++ repeatParents φ (fun t => extra (r :: t)) rs)

private def Earlier (a b : Endpoint) : Prop :=
  ∃ p q : Ref, a.2 = some p ∧ b.2 = some q ∧ p.column < q.column

private theorem lex_at {α : Type} {r : α → α → Prop} {as bs : List α} {k : Nat}
    (hpre : ∀ j, j < k → as[j]? = bs[j]?)
    (hd : (as[k]? = none ∧ ∃ y, bs[k]? = some y) ∨
      ∃ x y, as[k]? = some x ∧ bs[k]? = some y ∧ r x y) :
    List.Lex r as bs := by
  induction k generalizing as bs with
  | zero =>
    cases as <;> cases bs <;> simp at hd
    · exact List.Lex.nil
    · exact List.Lex.rel hd
  | succ k ih =>
    have h := hpre 0 (by omega)
    cases as <;> cases bs <;> simp at h
    · simp at hd
    · subst h
      exact List.Lex.cons (ih (fun j hj => hpre (j+1) (by omega)) hd)

private theorem ParentLt.earlier {a b : Column} (h : ParentLt a b) :
    List.Lex Earlier (a.toList.map RL) (b.toList.map RL) := by
  obtain ⟨k, hpre, hd⟩ := h
  apply lex_at (k := k)
  · simpa using hpre
  rcases hd with ⟨ha, y, hb⟩ | ⟨x, y, p, q, hx, hy, hp, hq, hpq, _⟩
  · exact Or.inl ⟨by simp [ha], RL y, by simp [hb]⟩
  · exact Or.inr ⟨RL x, RL y, by simp [hx], by simp [hy], p, q, hp, hq, hpq⟩

theorem ParentLt.parents_lt {a b : Column} (h : ParentLt a b) :
    List.Lex (· < ·) (parents a) (parents b) := by
  unfold parents
  have hl := h.earlier
  generalize a.toList.map RL = xs, b.toList.map RL = ys at hl ⊢
  induction hl with
  | nil => exact List.Lex.nil
  | cons _ ih => exact List.Lex.cons ih
  | rel hr =>
    obtain ⟨p, q, hp, hq, hpq⟩ := hr
    exact List.Lex.rel (by simp [parentNumber, hp, hq, hpq])

/-- The order is preserved for *any* common rule for the extra copies. -/
theorem ParentLt.repeat_lt {a b : Column} (h : ParentLt a b)
    {φ : Nat → Nat} (hφ : StrictMono φ) (extra : List Endpoint → Nat) :
    List.Lex (· < ·) (repeatParents φ extra (a.toList.map RL))
      (repeatParents φ extra (b.toList.map RL)) := by
  have hl := h.earlier
  generalize a.toList.map RL = xs, b.toList.map RL = ys at hl ⊢
  induction hl generalizing extra with
  | nil => simp only [repeatParents]; exact List.Lex.nil
  | @cons x _ _ _ ih =>
    simp only [repeatParents]
    exact List.Lex.cons (List.Lex.append_left _ (ih (fun t => extra (x :: t))) _)
  | rel hr =>
    obtain ⟨p, q, hp, hq, hpq⟩ := hr
    simp only [repeatParents]
    exact List.Lex.rel (by simpa [parentNumber, hp, hq] using hφ hpq)

/-- A column in the first copy block of a frame with root column `cr`. -/
def shiftParent (cr w p : Nat) := if cr ≤ p then p + w else p

theorem shiftParent_strict (cr w : Nat) : StrictMono (shiftParent cr w) := by
  intro p q hpq
  unfold shiftParent
  split <;> split <;> omega

/-- On a common prefix of values, the next value and the parent list
give exactly the same strict order. -/
theorem build_parents_iff {f t t' : List Nat} {v v' : Nat} {A B : Mountain}
    {a b : Column} (ha : build (f ++ v :: t) = .ok A) (hb : build (f ++ v' :: t') = .ok B)
    (hca : A[f.length]? = some a) (hcb : B[f.length]? = some b) :
    List.Lex (· < ·) (parents a) (parents b) ↔ v < v' := by
  have aux : ∀ {i j : Nat} {s s' : List Nat} {M N : Mountain} {x y : Column},
      build (f ++ i :: s) = .ok M → build (f ++ j :: s') = .ok N →
      M[f.length]? = some x → N[f.length]? = some y → i < j →
      List.Lex (· < ·) (parents x) (parents y) := by
    intro i j s s' M N x y hM hN hx hy hij
    obtain ⟨c, d, hc, hd, h⟩ := build_parentLt hM hN hij
    rw [hx, Option.some.injEq] at hc
    rw [hy, Option.some.injEq] at hd
    subst c d
    exact h.parents_lt
  refine ⟨fun h => ?_, aux ha hb hca hcb⟩
  rcases lt_trichotomy v v' with hlt | heq | hgt
  · exact hlt
  · subst v'
    have he := build_common_prefix (front := f ++ [v]) (leftTail := t) (rightTail := t')
      (by simpa using ha) (by simpa using hb) (show f.length < _ by simp)
    rw [hca, hcb, Option.some.injEq] at he
    subst b
    exact (List.lex_asymm (fun h => lt_asymm h) h h).elim
  · exact (List.lex_asymm (fun h => lt_asymm h) h (aux hb ha hcb hca hgt)).elim

end WyPto.Cmp

#print axioms WyPto.Cmp.build_parents_iff
#print axioms WyPto.Cmp.ParentLt.repeat_lt
