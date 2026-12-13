import OneYBounds.Order
import OneYBounds.Rank

/-!
# A child node is below its parent

`SeqNode b s` says that the number `b` stands for the generated sequence `s`:
for a nonempty `s`, `b` is a node of `T` whose last entry carries the diagram
of `s`; for an empty `s`, `b` is any number that is not a node.

In the standard model, below the root `0` there is a node of every seed
(`start`), and below a node of a nonempty `s` there is, for each `N`, a number
standing for `s[N]` (`child`; docs/task.md 1-3-3-4). So a presentation whose
formula is `Order.formula` has order type greater than |1-Y| (`lt_type`).
-/

namespace OneYBounds.Child

open OneY.RootIndexed OneY.Numeric
open Code Form Check Tree CheckStd TreeStd
open Z2BM4.DiagramColumns (below pair)

/-- A nonempty diagram is a valid diagram code. -/
theorem diag_code (D : Diagram) (h : 0 < D.size) : Diag (M := Std) (diagram D) := by
  refine ⟨D.size, lst (D.atoms.map atom), rfl, below_std.mpr h, _,
    len_lst_map atom D.atoms, ?_⟩
  rintro (i : Nat) hi
  have hi := below_std.mp hi
  have v := D.valid _ (List.getElem_mem hi)
  unfold Atom.Valid at v
  exact ⟨_, at_lst_map atom D.atoms hi, D.atoms[i].layer, D.atoms[i].root, D.atoms[i].parent,
    D.atoms[i].child, rfl, below_succ_std v.1, below_std.mpr v.2.1, below_std.mpr v.2.2⟩

/-- `b` stands for the generated sequence `s`. -/
def SeqNode (b : Nat) (s : GeneratedExpr) : Prop :=
  (s.val.values ≠ [] ∧ Node (M := Std) b ∧
    ∃ l c, IsCode b (l ++ [pr (diagram (exprDiagram s.val)) c])) ∨
  (s.val.values = [] ∧ ¬ Node (M := Std) b)

theorem size_pos {s : ZeroY.Expr} (h : s.values ≠ []) : 0 < (exprDiagram s).size :=
  List.length_pos_iff.mpr h

/-- Below the root there is a node of every seed. -/
theorem start (m : Nat) : ∃ b, SeqNode b (Gen.seed m) ∧ Ord (M := Std) b (0 : Nat) := by
  have hs : (Gen.seed m).val.values ≠ [] := by simp [Gen.seed, ZeroY.Expr.seed]
  let e := pr (diagram (exprDiagram (Gen.seed m).val)) 0
  have hlast : Link (M := Std) (lst ([] ++ [e])) ([] : List Nat).length :=
    ⟨e, at_lst _ (by simp), _, (0 : Nat), rfl, diag_code _ (size_pos hs), .inl ⟨rfl, rfl⟩⟩
  obtain ⟨b, hb, hn, hlt⟩ := exists_child isCode_zero node_zero e hlast
  exact ⟨b, .inl ⟨hs, hn, [], 0, hb⟩, hlt⟩

/-- Below a node of a nonempty `s` there is, for each `N`, a number standing for
`s[N]`. If it is a node, its first entry is the first entry of `b`. -/
theorem child (b : Nat) (s : GeneratedExpr) (hb : SeqNode b s) (hs : s.val.values ≠ [])
    (N : Nat) : ∃ c, SeqNode c (Gen.expand s N) ∧ Ord (M := Std) c b ∧
      (Node (M := Std) c → ∀ v, At (M := Std) b (0 : Nat) v → At (M := Std) c (0 : Nat) v) := by
  rcases hb with ⟨-, hn, l, c₀, hb⟩ | ⟨he, -⟩
  · by_cases hN : (Gen.expand s N).val.values = []
    · exact ⟨(3 : Nat), .inr ⟨hN, not_node_three⟩, .inr (.inl ⟨not_node_three, hn⟩),
        fun h => absurd h not_node_three⟩
    · obtain ⟨c, hc⟩ := Cert.exists_accept s.val hs N hN
      let d := diagram (exprDiagram s.val)
      let e := pr (diagram (exprDiagram (Gen.expand s N).val)) (step c)
      have hlast : Link (M := Std) (lst (l ++ [pr d c₀] ++ [e])) (l ++ [pr d c₀]).length := by
        refine ⟨e, (at_iff (isCode_lst _) (by simp)).mpr (by simp), _, step c, rfl, diag_code _ (size_pos hN), .inr
          ⟨l.length, below_std.mpr (by simp), show l.length + 1 = _ by simp, pr d c₀, ?_, d, c₀, rfl,
            accept_code hc⟩⟩
        exact (at_iff (isCode_lst _) (by simp)).mpr (by simp)
      obtain ⟨y, hy, hyn, hlt⟩ := exists_child hb hn e hlast
      refine ⟨y, .inl ⟨hN, hyn, l ++ [pr d c₀], step c, hy⟩, hlt, fun _ v hv => ?_⟩
      have h0 : 0 < (l ++ [pr d c₀]).length := by simp
      refine (at_iff hy (by simp)).mpr ?_
      rw [(at_iff hb h0).mp hv, List.getElem_append_left h0]
  · exact absurd he hs

/-- A presentation whose formula is the formula of `P` has order type greater
than |1-Y|. -/
theorem lt_type {k : Nat} (p : Presentation₃ k) (hp : p.formula = Order.formula)
    (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) (hWF : WellFounded Step) :
    oneYType wo < Ordinal.type p.lt := by
  have hlt : ∀ x y, p.lt x y ↔ Ord (M := Std) x y := fun x y => by
    show interprets₃ p.formula x y ↔ _
    rw [hp]
    exact Order.interprets_iff x y
  refine oneYType_lt_type p.lt wo hWF SeqNode 0 (fun m => ?_) (fun b s hb hs N => ?_)
  · obtain ⟨b, hb, hlt'⟩ := start m
    exact ⟨b, hb, (hlt b 0).mpr hlt'⟩
  · obtain ⟨c, hc, hlt', -⟩ := child b s hb hs N
    exact ⟨c, hc, (hlt c b).mpr hlt'⟩

end OneYBounds.Child
