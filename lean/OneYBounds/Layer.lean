import OneYBounds.Child
import OneYBounds.LemmaA

/-!
# The order `P_L`

`P_L` is the order `P` in which only the nodes whose first diagram has all its
atoms in layers below `L` count as nodes (`Tree.OrdL`). Its formula is
`formulaL L`.

* `P_L` is a recursive strict linear order presented by an arithmetic formula
  (`arithmeticL`, `recursiveL`, `transitiveL`, `comparableL`).
* Lemma A' for `P_L` needs the supply sentence only for the layers below `L`
  (`minimumPrincipleL_true`).
* The descendants of a seed keep the first diagram of the seed. So if the
  atoms of the diagram of the seed `(1, m+1)` are in layers below `L`, the rank
  of the seed in 1-Y is below the order type of `P_L` (`typein_seed_lt_type`).
-/

namespace OneYBounds.Layer

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open L3
open OneY.RootIndexed OneY.Numeric
open Code Form Check Tree CheckStd TreeStd Child
open Z2BM4.DiagramColumns (below pair)

/-! ## `P_L` is a strict linear order of the standard model -/

theorem ordL_irrefl (L x : Nat) : ¬ OrdL (M := Std) L x x := by
  rintro (⟨-, -, h⟩ | ⟨h1, h2⟩ | ⟨-, -, h⟩)
  · exact Nat.lt_irrefl x (below_std.mp h)
  · exact h1 h2
  · exact kb_irrefl_code x h

theorem ordL_trans {L x y z : Nat} (h1 : OrdL (M := Std) L x y) (h2 : OrdL (M := Std) L y z) :
    OrdL (M := Std) L x z := by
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

theorem ordL_total (L x y : Nat) :
    x = y ∨ OrdL (M := Std) L x y ∨ OrdL (M := Std) L y x := by
  by_cases hx : NodeL (M := Std) L x <;> by_cases hy : NodeL (M := Std) L y
  · by_cases hxy : x = y
    · exact .inl hxy
    · obtain ⟨l, hl⟩ := node_code hx.1
      obtain ⟨m, hm⟩ := node_code hy.1
      have hne : l ≠ m := fun e => hxy (node_eq hx.1 hy.1 ((same_iff hl hm).mpr e))
      rcases kb_total l m hne with h | h
      · exact .inr (.inl (.inr (.inr ⟨hx, hy, (kb_code hl hm).mpr h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hy, hx, (kb_code hm hl).mpr h⟩)))
  · exact .inr (.inr (.inr (.inl ⟨hy, hx⟩)))
  · exact .inr (.inl (.inr (.inl ⟨hx, hy⟩)))
  · rcases Nat.lt_trichotomy x y with h | h | h
    · exact .inr (.inl (.inl ⟨hx, hy, below_std.mpr h⟩))
    · exact .inl h
    · exact .inr (.inr (.inl ⟨hy, hx, below_std.mpr h⟩))

/-! ## The formula of `P_L` -/

/-- The formula of `P_L`: number variable `0` comes before number variable `1`. -/
def ordLFm (L : Nat) : Arith.Fm := Tree.ordL (nm L) (.var 0) (.var 1)

theorem ordLFm_setFree (L : Nat) : (ordLFm L).setFree = true := rfl

/-- The comparison formula of `P_L` in the language of third-order arithmetic. -/
def formulaL (L : Nat) : OpenFormula sig₃ [N, N] := Reduct.formula (ordLFm L).twoF

theorem arithmeticL (L : Nat) :
    Item1ComparisonEvidence.Supported (· = N) (fun _ => False) (formulaL L) :=
  Reduct.formula_supported _ ((ordLFm L).supported_writeA _)

/-- In the full model the formula says `P_L` of the standard model. -/
theorem interprets_iffL (L x y : Nat) :
    interprets₃ (formulaL L) x y ↔ OrdL (M := Std) L x y := by
  unfold interprets₃ formulaL
  rw [Reduct.satisfies_endpoints]
  refine (Arith.Fm.twoF_read (M := Std) _ (ordLFm_setFree L) x y
    (fun _ => Classical.choice (Std.nonempty _))).trans ?_
  refine (Tree.holds_ordL std_models _ _ _ _ _).trans ?_
  rw [val_nm, numV_std]
  rfl

theorem irreflexiveL (L x : Nat) : ¬ interprets₃ (formulaL L) x x := by
  rw [interprets_iffL]; exact ordL_irrefl L x

theorem transitiveL (L : Nat) {x y z : Nat} (h1 : interprets₃ (formulaL L) x y)
    (h2 : interprets₃ (formulaL L) y z) : interprets₃ (formulaL L) x z := by
  rw [interprets_iffL] at *
  exact ordL_trans h1 h2

theorem comparableL (L x y : Nat) :
    x = y ∨ interprets₃ (formulaL L) x y ∨ interprets₃ (formulaL L) y x := by
  rw [interprets_iffL, interprets_iffL]
  exact ordL_total L x y

theorem ordLFm_bounded (L : Nat) : Decide.Fm.bounded (ordLFm L) = true := rfl

theorem ordL_iff_evalL (L x y : Nat) :
    OrdL (M := Std) L x y ↔ Decide.Fm.evalL (ordLFm L) [x, y] = true := by
  let μ : Nat → Z2BM4.DiagramColumns.Real Std := fun _ => Classical.choice (Std.nonempty _)
  have h := (Tree.holds_ordL std_models (nm L) (.var 0) (.var 1) (fun i => [x, y].getD i 0)
    μ).symm.trans (Decide.Fm.holds_std (ordLFm L) (ordLFm_bounded L) [x, y] μ)
  have hv : Arith.Tm.val (M := Std) (fun i => [x, y].getD i 0) (nm L) = L :=
    (val_nm (M := Std) L _).trans (numV_std L)
  rw [hv] at h
  exact h

/-- The order `P_L` is recursive. -/
theorem recursiveL (L : Nat) :
    ComputablePred (fun p : Nat × Nat => interprets₃ (formulaL L) p.1 p.2) := by
  refine ComputablePred.computable_iff.mpr ⟨fun p => Decide.Fm.evalL (ordLFm L) [p.1, p.2], ?_, ?_⟩
  · exact ((Decide.Fm.primrec_evalL (ordLFm L)).comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to_comp
  · funext p
    exact propext ((interprets_iffL L p.1 p.2).trans (ordL_iff_evalL L p.1 p.2))

/-! ## Lemma A' for `P_L` -/

/-- Lemma A' for `P_L` in a model of `Z2`. -/
theorem minimumSentenceL_true {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2) (L : Nat)
    {S : Supply.Data M} (hS : Supply.Holds S (numV L)) :
    (Item1CounterexampleSource.minimumSentence Reduct.mem2 (ordLFm L).twoF).TrueIn M := by
  refine (Item1CounterexampleSource.satisfies_iff_minimumSentence Reduct.mem2 _ M).mp ?_
  refine (Item1CounterexampleSource.satisfies_iff_minimal Reduct.mem2 _ M).mpr ?_
  intro X hX
  obtain ⟨x, hx, hmin⟩ := Minimum.minimumL hM hS X hX
  refine ⟨x, hx, fun y hy => hmin y ?_⟩
  have h := (Tree.holds_ordL hM _ _ _ _ _).mp
    ((Arith.Fm.twoF_read _ (ordLFm_setFree L) y x (fun _ => Classical.choice (M.nonempty _))).mp hy)
  rw [val_nm] at h
  exact h

/-- Lemma A' for `P_L` in a model of `theory₃ k`, given the sets of the supply
sentence for the layers below `L` in its reduct. -/
theorem minimumPrincipleL_true {k : Nat} {M : Structure.{0,0,0,0} sig₃}
    (hM : Theory.Models M (theory₃ k)) (L : Nat)
    {S : Supply.Data (Reduct.reduct M)} (hS : Supply.Holds S (numV L)) :
    (minimumPrinciple (formulaL L)).TrueIn M :=
  (Reduct.trueIn_minimumPrinciple M _).mpr
    (minimumSentenceL_true (Reduct.reduct_models M hM) L hS)

/-! ## Seeds below `P_L` -/

/-- The code of a diagram whose atoms are in layers below `L`. -/
theorem layDiag_diagram (D : Diagram) {L : Nat} (h : ∀ a ∈ D.atoms, a.layer < L) :
    LayDiag (M := Std) (diagram D) L := by
  refine ⟨D.size, lst (D.atoms.map atom), rfl, _, len_lst_map atom D.atoms, ?_⟩
  rintro (i : Nat) hi
  have hi := below_std.mp hi
  exact ⟨_, at_lst_map atom D.atoms hi, D.atoms[i].layer, D.atoms[i].root, D.atoms[i].parent,
    D.atoms[i].child, rfl, below_std.mpr (h _ (List.getElem_mem hi))⟩

/-- `b` stands for `s`, and if it is a node, it is a node of `P_L`. -/
def SeqNodeL (L b : Nat) (s : GeneratedExpr) : Prop :=
  SeqNode b s ∧ (Node (M := Std) b → NodeL (M := Std) L b)

/-- A seed whose diagram has its atoms in layers below `L` has a node in `P_L`. -/
theorem startL (m L : Nat) (hL : ∀ a ∈ (exprDiagram (Gen.seed m).val).atoms, a.layer < L) :
    ∃ b, SeqNodeL L b (Gen.seed m) := by
  have hs : (Gen.seed m).val.values ≠ [] := by simp [Gen.seed, ZeroY.Expr.seed]
  let e := pr (diagram (exprDiagram (Gen.seed m).val)) 0
  have hlast : Link (M := Std) (lst ([] ++ [e])) ([] : List Nat).length :=
    ⟨e, at_lst _ (by simp), _, (0 : Nat), rfl, diag_code _ (size_pos hs), .inl ⟨rfl, rfl⟩⟩
  obtain ⟨b, hb, hn, -⟩ := exists_child isCode_zero node_zero e hlast
  exact ⟨b, .inl ⟨hs, hn, [], 0, hb⟩, fun _ =>
    ⟨hn, e, (at_iff (i := 0) hb (by simp)).mpr rfl, _, (0 : Nat), rfl, layDiag_diagram _ hL⟩⟩

/-- Below a node of `P_L` for a nonempty `s` there is, for each `N`, a number
standing for `s[N]` in `P_L`. -/
theorem childL (L b : Nat) (s : GeneratedExpr) (hb : SeqNodeL L b s) (hs : s.val.values ≠ [])
    (N : Nat) : ∃ c, SeqNodeL L c (Gen.expand s N) ∧ OrdL (M := Std) L c b := by
  obtain ⟨c, hc, hlt, hfirst⟩ := child b s hb.1 hs N
  have hbn : Node (M := Std) b := by
    rcases hb.1 with ⟨-, hn, -⟩ | ⟨he, -⟩
    · exact hn
    · exact absurd he hs
  have hbL := hb.2 hbn
  have hcL : Node (M := Std) c → NodeL (M := Std) L c := by
    intro hcn
    obtain ⟨-, e, he, rest⟩ := hbL
    exact ⟨hcn, e, hfirst hcn e he, rest⟩
  refine ⟨c, ⟨hc, hcL⟩, ?_⟩
  rcases hlt with ⟨-, h, -⟩ | ⟨h1, -⟩ | ⟨h1, -, h3⟩
  · exact absurd hbn h
  · exact .inr (.inl ⟨fun h => h1 h.1, hbL⟩)
  · exact .inr (.inr ⟨hcL h1, hbL, h3⟩)

/-- A bound of the layers of the diagram of the seed `(1, m+1)`. -/
def seedBound (m : Nat) : Nat :=
  ((exprDiagram (Gen.seed m).val).atoms.map fun a => a.layer + 1).sum

theorem layer_lt_seedBound (m : Nat) :
    ∀ a ∈ (exprDiagram (Gen.seed m).val).atoms, a.layer < seedBound m := by
  intro a ha
  have le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum := by
    intro l x hx
    induction hx with
    | head => simp
    | tail _ _ ih => simp only [List.sum_cons]; omega
  have : a.layer + 1 ≤ seedBound m := le_sum (List.mem_map.mpr ⟨a, ha, rfl⟩)
  omega

/-- The rank of the seed `(1, m+1)` is below the order type of a presentation
of `P_L` with `L` the bound of the layers of its diagram. -/
theorem typein_seed_lt_type (m : Nat) (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (hr : ∀ x y, r x y ↔ OrdL (M := Std) (seedBound m) x y)
    [IsWellOrder GeneratedExpr GeneratedLt] (hWF : WellFounded Step) :
    Ordinal.typein GeneratedLt (Gen.seed m) < Ordinal.type r := by
  obtain ⟨b, hb⟩ := startL m (seedBound m) (layer_lt_seedBound m)
  refine (typein_le_of_node r hWF (SeqNodeL (seedBound m)) (fun b s hb hs N => ?_) _ b hb).trans_lt
    (Ordinal.typein_lt_type r b)
  obtain ⟨c, hc, hlt⟩ := childL _ b s hb hs N
  exact ⟨c, hc, (hr c b).mpr hlt⟩

end OneYBounds.Layer
