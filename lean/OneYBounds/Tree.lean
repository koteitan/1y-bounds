import OneYBounds.Check

/-!
# The tree `T` and the order `P` as formulas

A node of the tree `T` of docs/plan.md §2.1 is a list code whose entries are
pairs `(d, c)` of a diagram and a certificate:

* every diagram is nonempty and its atoms are valid (`diag`);
* the first certificate is `0`, and every later certificate is accepted by the
  checker for the step from the diagram before it (`link`);
* the code is the least code of its list (`node`), so that a list of
  entries has at most one node.

The order `P` (`ord x y`, read "x before y") puts the numbers that are not
nodes first, in the order of the numbers, and orders the nodes by the
Kleene–Brouwer order: `x` before `y` when `x` properly extends `y`, or `x` is to
the left of `y` at the first difference (`kb`).
-/

namespace OneYBounds.Tree

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real below member pair)
open Arith (Tm Fm push)
open Form Check

/-- The diagram `d = (size, al)` is nonempty and its atoms are valid. -/
def diag (d : Tm) : Fm :=
  dec2 d (.and (.lt .zero (.var 1)) (allAt (.var 0) (atomValid (.var 0) (.var 4))))

/-- Entry `i` of the list `σ` is a pair `(d, c)` of a diagram and a certificate:
`c = 0` when `i = 0`, and otherwise `c` is accepted for the step from the
diagram of entry `i - 1` to `d`. -/
def link (σ i : Tm) : Fm :=
  exAt σ i (dec2 (.var 0) (.and (diag (.var 1))
    (.or (.and (.eq (Tm.liftN 3 i) .zero) (.eq (.var 0) .zero))
      (.bex (Tm.liftN 3 i) (.and (.eq (.succ (.var 0)) (Tm.liftN 4 i))
        (exAt (Tm.liftN 4 σ) (.var 0) (dec2 (.var 0) (accept (.var 1) (.var 5) (.var 4)))))))))

/-- The lists `x` and `y` agree below `m`. -/
def agree (x y m : Tm) : Fm :=
  .ball m (exAt (Tm.liftN 1 x) (.var 0) (at_ (Tm.liftN 2 y) (.var 1) (.var 0)))

/-- The lists `x` and `y` have the same entries. -/
def same (x y : Tm) : Fm :=
  exLe x (.and (len (Tm.liftN 1 x) (.var 0)) (.and (len (Tm.liftN 1 y) (.var 0))
    (agree (Tm.liftN 1 x) (Tm.liftN 1 y) (.var 0))))

/-- `x` is a node: every entry links, and no smaller code has the same entries. -/
def node (x : Tm) : Fm :=
  exLe x (.and (len (Tm.liftN 1 x) (.var 0)) (.and (.ball (.var 0) (link (Tm.liftN 2 x) (.var 0)))
    (.ball (Tm.liftN 1 x) (.not (same (.var 0) (Tm.liftN 2 x))))))

/-- `x` properly extends `y`. -/
def pext (x y : Tm) : Fm :=
  exLe x (exLe (Tm.liftN 1 y) (.and (len (Tm.liftN 2 x) (.var 1)) (.and (len (Tm.liftN 2 y) (.var 0))
    (.and (.lt (.var 0) (.var 1)) (agree (Tm.liftN 2 x) (Tm.liftN 2 y) (.var 0))))))

/-- `x` is to the left of `y`: they agree below some `i` and differ at `i` with
the entry of `x` smaller. -/
def left (x y : Tm) : Fm :=
  exLe x (exLe (Tm.liftN 1 y) (.and (len (Tm.liftN 2 x) (.var 1)) (.and (len (Tm.liftN 2 y) (.var 0))
    (.bex (.var 1) (.and (.lt (.var 0) (.var 1)) (.and (agree (Tm.liftN 3 x) (Tm.liftN 3 y) (.var 0))
      (exAt (Tm.liftN 3 x) (.var 0) (exAt (Tm.liftN 4 y) (.var 1) (.lt (.var 1) (.var 0))))))))))

/-- The Kleene–Brouwer order: `x` before `y`. -/
def kb (x y : Tm) : Fm := .or (pext x y) (left x y)

/-- The order `P`: `x` before `y`. -/
def ord (x y : Tm) : Fm :=
  .or (.and (.not (node x)) (.and (.not (node y)) (.lt x y)))
    (.or (.and (.not (node x)) (node y)) (.and (node x) (.and (node y) (kb x y))))

/-- The atoms of the diagram `d = (size, al)` have layers below `bd`. -/
def layDiag (d bd : Tm) : Fm :=
  dec2 d (allAt (.var 0) (dec4 (.var 0) (.lt (.var 3) (Tm.liftN 9 bd))))

/-- `x` is a node whose first diagram has atoms of layers below `bd`. -/
def nodeL (bd x : Tm) : Fm :=
  .and (node x) (exAt x .zero (dec2 (.var 0) (layDiag (.var 1) (Tm.liftN 3 bd))))

/-- The order `P_bd`: the numbers that are not nodes of `nodeL bd` first, in the
order of the numbers, then the nodes of `nodeL bd` in the Kleene–Brouwer order. -/
def ordL (bd x y : Tm) : Fm :=
  .or (.and (.not (nodeL bd x)) (.and (.not (nodeL bd y)) (.lt x y)))
    (.or (.and (.not (nodeL bd x)) (nodeL bd y)) (.and (nodeL bd x) (.and (nodeL bd y) (kb x y))))

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- The meaning of `diag`. -/
def Diag (d : Num M) : Prop :=
  ∃ size al, d = pair size al ∧ below (Z2BM4.DiagramColumns.zero M) size ∧
    ∃ n, Len al n ∧ ∀ i, below i n → ∃ e, At al i e ∧ AtomValid e size

/-- The meaning of `link`. -/
def Link (σ i : Num M) : Prop :=
  ∃ e, At σ i e ∧ ∃ d c, e = pair d c ∧ Diag d ∧
    ((i = Z2BM4.DiagramColumns.zero M ∧ c = Z2BM4.DiagramColumns.zero M) ∨
      ∃ j, below j i ∧ Z2BM4.DiagramColumns.succ j = i ∧ ∃ e', At σ j e' ∧ ∃ d' c',
        e' = pair d' c' ∧ Accept d' d c)

/-- The meaning of `agree`. -/
def Agree (x y m : Num M) : Prop := ∀ i, below i m → ∃ v, At x i v ∧ At y i v

/-- The meaning of `same`. -/
def Same (x y : Num M) : Prop := ∃ n, Len x n ∧ Len y n ∧ Agree x y n

/-- The meaning of `node`. -/
def Node (x : Num M) : Prop :=
  ∃ n, Len x n ∧ (∀ i, below i n → Link x i) ∧ ∀ y, below y x → ¬ Same y x

/-- The meaning of `pext`. -/
def PExt (x y : Num M) : Prop := ∃ n m, Len x n ∧ Len y m ∧ below m n ∧ Agree x y m

/-- The meaning of `left`. -/
def Left (x y : Num M) : Prop :=
  ∃ n m, Len x n ∧ Len y m ∧ ∃ i, below i n ∧ below i m ∧ Agree x y i ∧
    ∃ a, At x i a ∧ ∃ b, At y i b ∧ below a b

/-- The meaning of `kb`. -/
def KB (x y : Num M) : Prop := PExt x y ∨ Left x y

/-- The meaning of `ord`. -/
def Ord (x y : Num M) : Prop :=
  (¬ Node x ∧ ¬ Node y ∧ below x y) ∨ (¬ Node x ∧ Node y) ∨ (Node x ∧ Node y ∧ KB x y)

/-- The meaning of `layDiag`. -/
def LayDiag (d bd : Num M) : Prop :=
  ∃ size al, d = pair size al ∧ ∃ n, Len al n ∧ ∀ i, below i n → ∃ e, At al i e ∧
    ∃ l r p c, e = pair l (pair r (pair p c)) ∧ below l bd

/-- The meaning of `nodeL`. -/
def NodeL (bd x : Num M) : Prop :=
  Node x ∧ ∃ e, At x (Z2BM4.DiagramColumns.zero M) e ∧ ∃ d c, e = pair d c ∧ LayDiag d bd

/-- The meaning of `ordL`. -/
def OrdL (bd x y : Num M) : Prop :=
  (¬ NodeL bd x ∧ ¬ NodeL bd y ∧ below x y) ∨ (¬ NodeL bd x ∧ NodeL bd y) ∨
    (NodeL bd x ∧ NodeL bd y ∧ KB x y)

variable (hM : Theory.Models M Z2)
include hM

theorem holds_diag (d : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (diag d).holds ν μ ↔ Diag (d.val ν) := by
  simp only [diag, Fm.holds, holds_dec2 hM, holds_allAt hM, holds_atomValid hM, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, Diag]

theorem holds_link (σ i : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (link σ i).holds ν μ ↔ Link (σ.val ν) (i.val ν) := by
  simp only [link, Fm.holds, holds_exAt hM, holds_dec2 hM, holds_diag hM, holds_accept hM,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Link]

theorem holds_agree (x y m : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (agree x y m).holds ν μ ↔ Agree (x.val ν) (y.val ν) (m.val ν) := by
  simp only [agree, Fm.holds, holds_exAt hM, holds_at hM, Arith.Tm.val, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Agree]

theorem holds_same (x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (same x y).holds ν μ ↔ Same (x.val ν) (y.val ν) := by
  simp only [same, holds_exLe, Fm.holds, holds_len hM, holds_agree hM, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Same]
  constructor
  · rintro ⟨n, -, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨n, bnd hM (le_of_len hM h.1), h⟩

theorem holds_node (x : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (node x).holds ν μ ↔ Node (x.val ν) := by
  simp only [node, holds_exLe, Fm.holds, holds_len hM, holds_link hM, holds_same hM,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Node]
  constructor
  · rintro ⟨n, -, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨n, bnd hM (le_of_len hM h.1), h⟩

theorem holds_pext (x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (pext x y).holds ν μ ↔ PExt (x.val ν) (y.val ν) := by
  simp only [pext, holds_exLe, Fm.holds, holds_len hM, holds_agree hM, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, PExt]
  constructor
  · rintro ⟨n, -, m, -, h⟩; exact ⟨n, m, h⟩
  · rintro ⟨n, m, h⟩
    exact ⟨n, bnd hM (le_of_len hM h.1), m, bnd hM (le_of_len hM h.2.1), h⟩

theorem holds_left (x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (left x y).holds ν μ ↔ Left (x.val ν) (y.val ν) := by
  simp only [left, holds_exLe, Fm.holds, holds_len hM, holds_agree hM, holds_exAt hM,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Left]
  constructor
  · rintro ⟨n, -, m, -, h⟩; exact ⟨n, m, h⟩
  · rintro ⟨n, m, h⟩
    exact ⟨n, bnd hM (le_of_len hM h.1), m, bnd hM (le_of_len hM h.2.1), h⟩

theorem holds_kb (x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (kb x y).holds ν μ ↔ KB (x.val ν) (y.val ν) := by
  simp only [kb, Fm.holds, holds_pext hM, holds_left hM, KB]

theorem holds_ord (x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (ord x y).holds ν μ ↔ Ord (x.val ν) (y.val ν) := by
  simp only [ord, Fm.holds, holds_node hM, holds_kb hM, Ord]

theorem holds_layDiag (d bd : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (layDiag d bd).holds ν μ ↔ LayDiag (d.val ν) (bd.val ν) := by
  simp only [layDiag, Fm.holds, holds_dec2 hM, holds_allAt hM, holds_dec4 hM, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, LayDiag]

theorem holds_nodeL (bd x : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (nodeL bd x).holds ν μ ↔ NodeL (bd.val ν) (x.val ν) := by
  simp only [nodeL, Fm.holds, holds_node hM, holds_exAt hM, holds_dec2 hM, holds_layDiag hM,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, NodeL]

theorem holds_ordL (bd x y : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (ordL bd x y).holds ν μ ↔ OrdL (bd.val ν) (x.val ν) (y.val ν) := by
  simp only [ordL, Fm.holds, holds_nodeL hM, holds_kb hM, OrdL]

end Meaning

end OneYBounds.Tree
