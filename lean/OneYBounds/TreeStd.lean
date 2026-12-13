import OneYBounds.Tree
import OneYBounds.CheckStd
import Mathlib.Data.Nat.Find

/-!
# The tree and the order in the standard model

In the standard model `Code.Std`:

* the order `P` (`Tree.Ord`) is a strict linear order (`ord_irrefl`,
  `ord_trans`, `ord_total`; docs/task.md 1-3-2-3);
* the root `0` is a node of the empty list (`node_zero`), the number `3` is not
  a node (`not_node_three`), and a node has a child node below it in `P` for
  every entry that links to it (`exists_child`).

The Kleene–Brouwer order of the codes is the order `kb` of the lists they code
(`kb_code`).
-/

namespace OneYBounds.TreeStd

open Code Form Check Tree CheckStd
open Z2BM4.DiagramColumns (below pair)

/-! ## The Kleene–Brouwer order on lists -/

/-- `kb l m`: `l` comes before `m` in the Kleene–Brouwer order. -/
def kb : List Nat → List Nat → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: l, b :: m => a < b ∨ (a = b ∧ kb l m)

theorem kb_irrefl : (l : List Nat) → ¬ kb l l
  | [] => id
  | a :: l => fun h => h.elim (Nat.lt_irrefl a) (fun h => kb_irrefl l h.2)

theorem kb_trans : (l m n : List Nat) → kb l m → kb m n → kb l n
  | [], _, _, h, _ => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _ => trivial
  | _ :: l, _ :: m, _ :: n, h1, h2 => by
      rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
      · exact .inl (Nat.lt_trans h1 h2)
      · exact .inl h1
      · exact .inl h2
      · exact .inr ⟨rfl, kb_trans l m n h1 h2⟩

theorem kb_total : (l m : List Nat) → l ≠ m → kb l m ∨ kb m l
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => .inr trivial
  | _ :: _, [], _ => .inl trivial
  | a :: l, b :: m, h => by
      rcases Nat.lt_trichotomy a b with hab | rfl | hab
      · exact .inl (.inl hab)
      · have : l ≠ m := fun e => h (e ▸ rfl)
        rcases kb_total l m this with h' | h'
        · exact .inl (.inr ⟨rfl, h'⟩)
        · exact .inr (.inr ⟨rfl, h'⟩)
      · exact .inr (.inl hab)

/-- `m` is a proper prefix of `l`. -/
def PPre (l m : List Nat) : Prop :=
  ∃ h : m.length < l.length, ∀ i (hi : i < m.length), l[i]'(Nat.lt_trans hi h) = m[i]

/-- `l` and `m` first differ at some index, where the entry of `l` is smaller. -/
def LeftAt (l m : List Nat) : Prop :=
  ∃ i, ∃ (hl : i < l.length) (hm : i < m.length),
    (∀ j (hj : j < i), l[j]'(by omega) = m[j]'(by omega)) ∧ l[i] < m[i]

theorem kb_iff : (l m : List Nat) → (kb l m ↔ PPre l m ∨ LeftAt l m)
  | [], m => by
      constructor
      · intro h; exact h.elim
      · rintro (⟨h, -⟩ | ⟨i, hl, -⟩)
        · exact absurd h (Nat.not_lt_zero _)
        · exact absurd hl (Nat.not_lt_zero _)
  | _ :: _, [] =>
      ⟨fun _ => .inl ⟨Nat.succ_pos _, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ => trivial⟩
  | a :: l, b :: m => by
      have ih := kb_iff l m
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact .inr ⟨0, Nat.succ_pos _, Nat.succ_pos _,
            fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩
        · rcases ih.mp h with ⟨h1, h2⟩ | ⟨i, hl, hm, h1, h2⟩
          · refine .inl ⟨by simp only [List.length_cons]; omega, fun i hi => ?_⟩
            match i, hi with
            | 0, _ => rfl
            | k + 1, hk => exact h2 k (by simp only [List.length_cons] at hk; omega)
          · refine .inr ⟨i + 1, by simp only [List.length_cons]; omega,
              by simp only [List.length_cons]; omega, fun j hj => ?_, h2⟩
            match j, hj with
            | 0, _ => rfl
            | k + 1, hk => exact h1 k (by omega)
      · rintro (⟨h1, h2⟩ | ⟨i, hl, hm, h1, h2⟩)
        · have hab : a = b := h2 0 (Nat.succ_pos _)
          refine .inr ⟨hab, ih.mpr (.inl ⟨by simp only [List.length_cons] at h1; omega,
            fun i hi => h2 (i + 1) (by simp only [List.length_cons]; omega)⟩)⟩
        · match i, hl, hm, h1, h2 with
          | 0, _, _, _, h2 => exact .inl h2
          | k + 1, hl, hm, h1, h2 =>
            refine .inr ⟨h1 0 (Nat.succ_pos _), ih.mpr (.inr ⟨k,
              by simp only [List.length_cons] at hl; omega,
              by simp only [List.length_cons] at hm; omega,
              fun j hj => h1 (j + 1) (by omega), h2⟩)⟩

/-! ## Codes of lists in the standard model -/

/-- `x` codes the list `l`. -/
def IsCode (x : Nat) (l : List Nat) : Prop :=
  ∃ b, x = pr l.length b ∧ ∀ i (h : i < l.length), Nat.beta b i = l[i]

theorem isCode_lst (l : List Nat) : IsCode (lst l) l :=
  ⟨Nat.unbeta l, rfl, fun _ h => beta_unbeta l h⟩

theorem len_iff {x : Nat} {l : List Nat} (hx : IsCode x l) {n : Nat} :
    Len (M := Std) x n ↔ n = l.length := by
  obtain ⟨b, rfl, -⟩ := hx
  constructor
  · rintro ⟨b', h⟩; exact (pr_inj h).1.symm
  · rintro rfl; exact ⟨b, rfl⟩

theorem at_iff {x : Nat} {l : List Nat} (hx : IsCode x l) {i : Nat} (hi : i < l.length)
    {v : Nat} : At (M := Std) x i v ↔ v = l[i] := by
  obtain ⟨b, rfl, hb⟩ := hx
  constructor
  · rintro ⟨n, b', h, he⟩
    obtain ⟨-, rfl⟩ := pr_inj h
    rw [← hb i hi]; exact (ent_std.mp he).symm
  · rintro rfl; exact ⟨l.length, b, rfl, ent_std.mpr (hb i hi)⟩

theorem code_of_len {x n : Nat} (h : Len (M := Std) x n) :
    ∃ l : List Nat, IsCode x l ∧ l.length = n := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨List.ofFn (fun i : Fin n => Nat.beta b i), ⟨b, ?_, fun i h => ?_⟩, by simp⟩
  · rw [List.length_ofFn]; rfl
  · simp

theorem code_unique {x : Nat} {l m : List Nat} (hl : IsCode x l) (hm : IsCode x m) : l = m := by
  have hlen : m.length = l.length := (len_iff hl).mp ((len_iff hm).mpr rfl)
  apply List.ext_getElem hlen.symm
  intro i h1 h2
  exact (at_iff hm h2).mp ((at_iff hl h1).mpr rfl)

theorem agree_iff {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) {k : Nat}
    (hl : k ≤ l.length) (hm : k ≤ m.length) :
    Agree (M := Std) x y k ↔ ∀ i (h : i < k), l[i]'(by omega) = m[i]'(by omega) := by
  constructor
  · intro h (i : Nat) hi
    obtain ⟨v, hv1, hv2⟩ := h i (below_std.mpr hi)
    rw [← (at_iff hx (by omega)).mp hv1, ← (at_iff hy (by omega)).mp hv2]
  · rintro h (i : Nat) hi
    have hi := below_std.mp hi
    exact ⟨l[i], (at_iff hx (by omega)).mpr rfl, (at_iff hy (by omega)).mpr (h i hi)⟩

theorem same_iff {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) :
    Same (M := Std) x y ↔ l = m := by
  constructor
  · rintro ⟨n, h1, h2, h3⟩
    obtain rfl := (len_iff hx).mp h1
    have e2 := (len_iff hy).mp h2
    have h := (agree_iff hx hy le_rfl (by omega)).mp h3
    exact List.ext_getElem e2 fun i h1 _ => h i h1
  · rintro rfl
    exact ⟨l.length, (len_iff hx).mpr rfl, (len_iff hy).mpr rfl,
      (agree_iff hx hy le_rfl le_rfl).mpr fun _ _ => rfl⟩

theorem pext_iff {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) :
    PExt (M := Std) x y ↔ PPre l m := by
  constructor
  · rintro ⟨n, k, h1, h2, h3, h4⟩
    obtain rfl := (len_iff hx).mp h1
    obtain rfl := (len_iff hy).mp h2
    have h3 := below_std.mp h3
    exact ⟨h3, (agree_iff hx hy (by omega) le_rfl).mp h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨l.length, m.length, (len_iff hx).mpr rfl, (len_iff hy).mpr rfl, below_std.mpr h1,
      (agree_iff hx hy (by omega) le_rfl).mpr h2⟩

theorem left_iff {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) :
    Left (M := Std) x y ↔ LeftAt l m := by
  constructor
  · rintro ⟨n, k, h1, h2, i, hi1, hi2, h3, a, ha, b, hb, hab⟩
    obtain rfl := (len_iff hx).mp h1
    obtain rfl := (len_iff hy).mp h2
    have hi1 := below_std.mp hi1
    have hi2 := below_std.mp hi2
    refine ⟨i, hi1, hi2, (agree_iff hx hy (by omega) (by omega)).mp h3, ?_⟩
    rw [← (at_iff hx hi1).mp ha, ← (at_iff hy hi2).mp hb]
    exact below_std.mp hab
  · rintro ⟨i, hi1, hi2, h3, hlt⟩
    exact ⟨l.length, m.length, (len_iff hx).mpr rfl, (len_iff hy).mpr rfl, i,
      below_std.mpr hi1, below_std.mpr hi2, (agree_iff hx hy (by omega) (by omega)).mpr h3,
      l[i], (at_iff hx hi1).mpr rfl, m[i], (at_iff hy hi2).mpr rfl, below_std.mpr hlt⟩

/-- The Kleene–Brouwer order of two codes is the order `kb` of their lists. -/
theorem kb_code {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) :
    KB (M := Std) x y ↔ kb l m := by
  show PExt (M := Std) x y ∨ Left (M := Std) x y ↔ _
  rw [pext_iff hx hy, left_iff hx hy, kb_iff]

theorem kb_codes {x y : Nat} (h : KB (M := Std) x y) :
    ∃ l m, IsCode x l ∧ IsCode y m ∧ kb l m := by
  have hlen : (∃ n, Len (M := Std) x n) ∧ ∃ n, Len (M := Std) y n := by
    rcases h with ⟨n, k, h1, h2, -⟩ | ⟨n, k, h1, h2, -⟩ <;> exact ⟨⟨n, h1⟩, ⟨k, h2⟩⟩
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ := hlen
  obtain ⟨l, hl, -⟩ := code_of_len hn
  obtain ⟨m, hm, -⟩ := code_of_len hk
  exact ⟨l, m, hl, hm, (kb_code hl hm).mp h⟩

/-! ## Nodes -/

theorem same_symm {x y : Nat} (h : Same (M := Std) x y) : Same (M := Std) y x := by
  obtain ⟨n, h1, h2, h3⟩ := h
  exact ⟨n, h2, h1, fun i hi => (h3 i hi).imp fun _ h => ⟨h.2, h.1⟩⟩

/-- Two nodes with the same entries are equal. -/
theorem node_eq {x y : Nat} (hx : Node (M := Std) x) (hy : Node (M := Std) y)
    (h : Same (M := Std) x y) : x = y := by
  obtain ⟨_, _, _, hxm⟩ := hx
  obtain ⟨_, _, _, hym⟩ := hy
  rcases Nat.lt_trichotomy x y with hlt | heq | hlt
  · exact absurd h (hym x (below_std.mpr hlt))
  · exact heq
  · exact absurd (same_symm h) (hxm y (below_std.mpr hlt))

theorem node_code {x : Nat} (h : Node (M := Std) x) : ∃ l, IsCode x l := by
  obtain ⟨n, hn, -⟩ := h
  obtain ⟨l, hl, -⟩ := code_of_len hn
  exact ⟨l, hl⟩

/-! ## The order `P` is a strict linear order -/

theorem kb_irrefl_code (x : Nat) : ¬ KB (M := Std) x x := by
  intro h
  obtain ⟨l, m, hl, hm, h⟩ := kb_codes h
  rw [code_unique hm hl] at h
  exact kb_irrefl l h

theorem kb_trans_code {x y z : Nat} (h1 : KB (M := Std) x y) (h2 : KB (M := Std) y z) :
    KB (M := Std) x z := by
  obtain ⟨l, m, hl, hm, h1⟩ := kb_codes h1
  obtain ⟨m', n, hm', hn, h2⟩ := kb_codes h2
  rw [code_unique hm' hm] at h2
  exact (kb_code hl hn).mpr (kb_trans l m n h1 h2)

theorem ord_irrefl (x : Nat) : ¬ Ord (M := Std) x x := by
  rintro (⟨-, -, h⟩ | ⟨h1, h2⟩ | ⟨-, -, h⟩)
  · exact Nat.lt_irrefl x (below_std.mp h)
  · exact h1 h2
  · exact kb_irrefl_code x h

theorem ord_trans {x y z : Nat} (h1 : Ord (M := Std) x y) (h2 : Ord (M := Std) y z) :
    Ord (M := Std) x z := by
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
    rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact .inl ⟨a1, b2, below_std.mpr (Nat.lt_trans (below_std.mp a3) (below_std.mp b3))⟩
  · exact .inr (.inl ⟨a1, b2⟩)
  · exact absurd b1 a2
  · exact absurd a2 b1
  · exact absurd a2 b1
  · exact .inr (.inl ⟨a1, b2⟩)
  · exact absurd a2 b1
  · exact absurd a2 b1
  · exact .inr (.inr ⟨a1, b2, kb_trans_code a3 b3⟩)

theorem ord_total (x y : Nat) : x = y ∨ Ord (M := Std) x y ∨ Ord (M := Std) y x := by
  by_cases hx : Node (M := Std) x <;> by_cases hy : Node (M := Std) y
  · by_cases hxy : x = y
    · exact .inl hxy
    · obtain ⟨l, hl⟩ := node_code hx
      obtain ⟨m, hm⟩ := node_code hy
      have hne : l ≠ m := fun e => hxy (node_eq hx hy ((same_iff hl hm).mpr e))
      rcases kb_total l m hne with h | h
      · exact .inr (.inl (.inr (.inr ⟨hx, hy, (kb_code hl hm).mpr h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hy, hx, (kb_code hm hl).mpr h⟩)))
  · exact .inr (.inr (.inr (.inl ⟨hy, hx⟩)))
  · exact .inr (.inl (.inr (.inl ⟨hx, hy⟩)))
  · rcases Nat.lt_trichotomy x y with h | h | h
    · exact .inr (.inl (.inl ⟨hx, hy, below_std.mpr h⟩))
    · exact .inl h
    · exact .inr (.inr (.inl ⟨hy, hx, below_std.mpr h⟩))

/-! ## Existence of nodes -/

/-- A link reads only the entries up to its index. -/
theorem link_congr {x y : Nat} {l m : List Nat} (hx : IsCode x l) (hy : IsCode y m) {i : Nat}
    (hil : i < l.length) (him : i < m.length)
    (h : ∀ j (hj : j ≤ i), l[j]'(by omega) = m[j]'(by omega)) :
    Link (M := Std) x i → Link (M := Std) y i := by
  rintro ⟨e, he, d, c, rfl, hd, hc⟩
  have he := (at_iff hx hil).mp he
  refine ⟨_, (at_iff hy him).mpr (he.trans (h i le_rfl)), d, c, rfl, hd, ?_⟩
  rcases hc with hc | ⟨j, hj, hji, e', he', d', c', rfl, ha⟩
  · exact .inl hc
  · have hj := below_std.mp hj
    have he' := (at_iff hx (by omega)).mp he'
    exact .inr ⟨j, below_std.mpr hj, hji, _,
      (at_iff hy (by omega)).mpr (he'.trans (h j (by omega))), d', c', rfl, ha⟩

/-- A list whose entries all link has a node. -/
theorem exists_node {x₀ : Nat} {l : List Nat} (h0 : IsCode x₀ l)
    (hlink : ∀ i, i < l.length → Link (M := Std) x₀ i) :
    ∃ x, IsCode x l ∧ Node (M := Std) x := by
  classical
  have ex : ∃ x, IsCode x l := ⟨x₀, h0⟩
  have hx : IsCode (Nat.find ex) l := Nat.find_spec ex
  refine ⟨Nat.find ex, hx, l.length, (len_iff hx).mpr rfl, fun i hi => ?_, fun y hy hs => ?_⟩
  · have hi := below_std.mp hi
    exact link_congr h0 hx hi hi (fun _ _ => rfl) (hlink i hi)
  · have ⟨n, hn, _⟩ := hs
    obtain ⟨m, hm, -⟩ := code_of_len hn
    have e := (same_iff hm hx).mp hs
    subst e
    exact Nat.find_min ex (below_std.mp hy) hm

/-- The root `0` is the node of the empty list. -/
theorem isCode_zero : IsCode (0 : Nat) [] := ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem node_zero : Node (M := Std) (0 : Nat) :=
  ⟨(0 : Nat), (len_iff isCode_zero).mpr rfl, fun _ hi => absurd (below_std.mp hi) (Nat.not_lt_zero _),
    fun _ hy => absurd (below_std.mp hy) (Nat.not_lt_zero _)⟩

/-- The number `3` codes no list, so it is not a node. -/
theorem not_len_three (n : Nat) : ¬ Len (M := Std) (3 : Nat) n := by
  rintro ⟨(b : Nat), h⟩
  have h' : (n + b) * (n + b) + n = 3 := h.symm
  rcases Nat.lt_or_ge (n + b) 2 with hs | hs
  · have : n + b = 0 ∨ n + b = 1 := by omega
    rcases this with e | e <;> rw [e] at h' <;> omega
  · have : 2 * 2 ≤ (n + b) * (n + b) := Nat.mul_le_mul hs hs
    omega

theorem not_node_three : ¬ Node (M := Std) (3 : Nat) := by
  rintro ⟨(n : Nat), hn, -⟩
  exact not_len_three n hn

/-- A node `x` of `l` has, for each entry `e` that links to `l`, a child node of
`l ++ [e]` below it in `P`. -/
theorem exists_child {x : Nat} {l : List Nat} (hx : IsCode x l) (hn : Node (M := Std) x)
    (e : Nat) (hlast : Link (M := Std) (lst (l ++ [e])) l.length) :
    ∃ y, IsCode y (l ++ [e]) ∧ Node (M := Std) y ∧ Ord (M := Std) y x := by
  obtain ⟨n, hlen, hlink, hmin⟩ := hn
  obtain rfl := (len_iff hx).mp hlen
  have h0 := isCode_lst (l ++ [e])
  have hall : ∀ i, i < (l ++ [e]).length → Link (M := Std) (lst (l ++ [e])) i := by
    intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    rcases Nat.lt_or_ge i l.length with hil | hil
    · refine link_congr hx h0 hil (by simp; omega) (fun j hj => ?_) (hlink i (below_std.mpr hil))
      rw [List.getElem_append_left (by omega)]
    · have : i = l.length := by omega
      subst this
      exact hlast
  obtain ⟨y, hy, hyn⟩ := exists_node h0 hall
  refine ⟨y, hy, hyn, .inr (.inr ⟨hyn, ⟨l.length, hlen, hlink, hmin⟩, ?_⟩)⟩
  refine (kb_code hy hx).mpr ((kb_iff _ _).mpr (.inl ⟨by simp, fun i hi => ?_⟩))
  rw [List.getElem_append_left hi]

end OneYBounds.TreeStd
