import WyPto.Transfer.Cuts

/-!
# Subdividing the edges of a column

An edge records the address of the parent and the exponent of the step.
A zero step through a parent is replaced by a ladder at each extra
node of that parent, followed by the original step at its last image.
-/

namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical
noncomputable section

def degree (s : Row) : Nat := by
  classical
  exact if h : ∃ i, s.coeff i ≠ 0 then Nat.find h else 0

@[simp] theorem degree_bump (s : Row) (d : Nat) : degree (Row.bump s d) = d := by
  have h : (Row.bump s d).coeff d ≠ 0 := by simp
  rw [degree, dif_pos (show ∃ i, (Row.bump s d).coeff i ≠ 0 from ⟨d,h⟩)]
  exact le_antisymm (Nat.find_min' _ h) (le_of_not_gt fun ht =>
    (Nat.find_spec (show ∃ i, (Row.bump s d).coeff i ≠ 0 from ⟨d,h⟩)) (Row.coeff_bump_low ht))

abbrev Edge := Ref × Nat

def tag (x : Cell) : Edge := (x.left.getD ⟨0,0⟩,degree x.row)
def edges (a : Column) := a.toList.tail.map tag
def col (A : Mountain) (p : Nat) := A[p]?.getD #[]
def row (A : Mountain) (p i : Nat) := ((col A p)[i]?.getD phantom).row

def steps (B : Mountain) (p i : Nat) : List Edge :=
  (List.range (degree (row B p (i+1)) + 1)).map fun d => (⟨p,i⟩,d)

def chain {α : Type} (g : Nat → List α) (l u : Nat) :=
  (List.range' l (u-l)).flatMap g

@[simp] theorem chain_self {α : Type} (g : Nat → List α) (l : Nat) :
    chain g l l = [] := by simp [chain]

theorem chain_split {α : Type} (g : Nat → List α) {l j u : Nat} (h : l ≤ j) (k : j ≤ u) :
    chain g l u = chain g l j ++ chain g j u := by
  unfold chain
  rw [show u-l = j-l + (u-j) by omega,← List.range'_append, List.flatMap_append]
  simp [Nat.add_sub_cancel' h]

@[simp] theorem chain_one {α : Type} (g : Nat → List α) (l : Nat) :
    chain g l (l+1) = g l := by simp [chain]

structure Map where
  dest : Nat → Nat
  pos : Nat → Nat → Nat

namespace Map

def comp (G F : Map) : Map where
  dest := G.dest ∘ F.dest
  pos p := G.pos (F.dest p) ∘ F.pos p

def last (F : Map) (p i : Nat) := F.pos p (i+1) - 1

def send (F : Map) (B : Mountain) (e : Edge) : List Edge :=
  let p := e.1.column
  let i := e.1.index
  (if e.2 = 0 then chain (steps B (F.dest p)) (F.pos p i) (F.last p i) else []) ++
    [(⟨F.dest p,F.last p i⟩,e.2)]

/-- Even a root column, which can have a new prefix of edges at
each old node, retains the degree of the step to the next old node. -/
structure Shape (F : Map) (A B : Mountain) (p : Nat) : Prop where
  zero : F.pos p 0 = 0
  end_eq : F.pos p (col A p).size = (col B (F.dest p)).size
  strict : ∀ i, i < (col A p).size → F.pos p i < F.pos p (i+1)
  deg : ∀ i, i+1 < (col A p).size →
    degree (row B (F.dest p) (F.pos p (i+1))) = degree (row A p (i+1))

variable {F G : Map} {A B C : Mountain} {p i : Nat}

theorem Shape.mono (h : F.Shape A B p) {j : Nat} (hl : i ≤ j) (hj : j ≤ (col A p).size) :
    F.pos p i ≤ F.pos p j := by
  induction j, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih (by omega)).trans (h.strict j (by omega)).le

theorem Shape.bound (h : F.Shape A B p) (hi : i < (col A p).size) :
    F.pos p i < (col B (F.dest p)).size :=
  (h.strict i hi).trans_le ((h.mono hi le_rfl).trans_eq h.end_eq)

theorem Shape.last_succ (h : F.Shape A B p) (hi : i < (col A p).size) :
    F.last p i + 1 = F.pos p (i+1) := Nat.sub_add_cancel (h.strict i hi).bot_lt

theorem Shape.last_ge (h : F.Shape A B p) (hi : i < (col A p).size) :
    F.pos p i ≤ F.last p i := Nat.le_sub_one_of_lt (h.strict i hi)

theorem Shape.last_lt (h : F.Shape A B p) (hi : i < (col A p).size) :
    F.last p i < (col B (F.dest p)).size :=
  (h.last_succ hi).trans_le ((h.mono hi le_rfl).trans_eq h.end_eq)

theorem Shape.send_steps (h : F.Shape A B p) (hi : i+1 < (col A p).size) :
    (steps A p i).flatMap (F.send B) =
      chain (steps B (F.dest p)) (F.pos p i) (F.pos p (i+1)) := by
  have h0 : i < (col A p).size := by omega
  rw [chain_split _ (h.last_ge h0) ((h.last_succ h0).symm ▸ Nat.le_succ _ :
    F.last p i ≤ F.pos p (i+1))]
  have he : chain (steps B (F.dest p)) (F.last p i) (F.pos p (i+1)) =
      steps B (F.dest p) (F.last p i) := by rw [← h.last_succ h0, chain_one]
  rw [he]
  simp [steps, List.range_succ_eq_map, send, h.last_succ h0, h.deg i hi,
    List.flatMap_map, Function.comp_def]
  generalize List.range _ = xs
  induction xs <;> simp_all

theorem Shape.send_chain (h : F.Shape A B p) {j : Nat} (hl : i ≤ j) (hj : j < (col A p).size) :
    (chain (steps A p) i j).flatMap (F.send B) =
      chain (steps B (F.dest p)) (F.pos p i) (F.pos p j) := by
  induction j, hl using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [chain_split _ hij (Nat.le_succ j), chain_one, List.flatMap_append,
      ih (by omega), h.send_steps ‹j+1 < _›,
      ← chain_split _ (h.mono hij (by omega)) (h.strict j (by omega)).le]

/-- Composing the two substitutions only needs regularity of the
parent column. In particular the final column need not have been built. -/
theorem send_comp (h : F.Shape A B p) (k : G.Shape B C (F.dest p))
    (hi : i < (col A p).size) (d : Nat) :
    (F.send B (⟨p,i⟩,d)).flatMap (G.send C) =
      (G.comp F).send C (⟨p,i⟩,d) := by
  have he : G.last (F.dest p) (F.last p i) = (G.comp F).last p i := by
    change G.pos _ (F.last p i + 1) - 1 = _
    rw [h.last_succ hi]
    rfl
  cases d with
  | succ d =>
    simp only [send, Nat.succ_ne_zero, if_false, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, he]
    rfl
  | zero =>
    have lt := h.last_lt hi
    have le := k.last_ge lt
    have eq := k.send_chain (h.last_ge hi) lt
    simp only [send, if_true, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, eq, ← List.append_assoc,
      ← chain_split _ (k.mono (h.last_ge hi) lt.le) le]
    rw [he]
    rfl

end Map
end
end WyPto.Chain.Subdivision
