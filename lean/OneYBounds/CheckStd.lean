import OneYBounds.Check
import OneYBounds.Code

/-!
# The checker formula accepts the codes of accepted certificates

In the standard model `Code.Std`, the meaning `Check.Accept` of the checker
formula holds for the codes of every certificate accepted by `Cert.Accept`
(`accept_code`, docs/task.md 1-3-2-2).
-/

namespace OneYBounds.CheckStd

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open OneY.RootIndexed
open Free (Term Fact)
open Code Check Form
open Z2BM4.DiagramColumns (below pair)

/-! ## Reading in the standard model -/

theorem numV_std (n : Nat) : numV (M := Std) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem pair_std (a b : Nat) : pair (M := Std) a b = pr a b := rfl

theorem genV_std (i : Nat) : genV (M := Std) i = pr 1 i := by
  show pair (M := Std) (numV 1) i = _; rw [numV_std]; rfl

theorem witV_std (I i : Nat) : witV (M := Std) I i = pr 2 (pr I i) := by
  show pair (M := Std) (numV 2) (pair I i) = _; rw [numV_std]; rfl

theorem ltV_std (a b : Nat) : ltV (M := Std) a b = pr 1 (pr a b) := by
  show pair (M := Std) (numV 1) (pair a b) = _; rw [numV_std]; rfl

theorem relV_std (k r p c : Nat) : relV (M := Std) k r p c = pr 2 (pr k (pr r (pr p c))) := by
  show pair (M := Std) (numV 2) (pair k (pair r (pair p c))) = _; rw [numV_std]; rfl

theorem below_std {x y : Nat} : below (M := Std) x y ↔ x < y := std_below x y

theorem below_succ_std {r p : Nat} (h : r ≤ p) :
    below (M := Std) r (Z2BM4.DiagramColumns.succ p) := below_std.mpr (Nat.lt_succ_of_le h)

theorem ent_std {c i v : Nat} : Ent (M := Std) c i v ↔ Nat.beta c i = v := by
  constructor
  · intro h; exact (std_entry c i v).mp h.1
  · intro h
    refine ⟨(std_entry c i v).mpr h, fun w hw hv => ?_⟩
    have := (std_entry c i w).mp hv
    have := below_std.mp hw
    omega

theorem at_lst (l : List Nat) {i : Nat} (h : i < l.length) : At (M := Std) (lst l) i l[i] :=
  ⟨l.length, Nat.unbeta l, rfl, ent_std.mpr (beta_unbeta l h)⟩

theorem len_lst (l : List Nat) : Len (M := Std) (lst l) l.length := ⟨Nat.unbeta l, rfl⟩

theorem at_lst_map {α : Type} (f : α → Nat) (l : List α) {i : Nat} (h : i < l.length) :
    At (M := Std) (lst (l.map f)) i (f l[i]) := by
  have := at_lst (l.map f) (i := i) (by simpa using h)
  simpa using this

theorem len_lst_map {α : Type} (f : α → Nat) (l : List α) :
    Len (M := Std) (lst (l.map f)) l.length := by
  have := len_lst (l.map f)
  simpa using this

/-- An element of a list has an index. -/
theorem exists_index {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ i, ∃ hi : i < l.length, l[i] = x :=
  List.mem_iff_getElem.mp h

/-! ## Facts of lines -/

theorem factOf_line (x : Cert.Line) : FactOf (M := Std) (line x) (fact x.fact) := by
  cases x with
  | hyp φ =>
    refine .inl ⟨fact φ, ?_, rfl⟩
    show pr 1 (fact φ) = pair (M := Std) (numV 1) (fact φ); rw [numV_std]; rfl
  | trans a b c =>
    refine .inr (.inl ⟨term a, term b, term c, ?_, ?_⟩)
    · show pr 2 _ = pair (M := Std) (numV 2) _; rw [numV_std]; rfl
    · rw [ltV_std]; rfl
  | strict k i a b =>
    refine .inr (.inr (.inl ⟨k, term i, term a, term b, ?_, ?_⟩))
    · show pr 3 _ = pair (M := Std) (numV 3) _; rw [numV_std]; rfl
    · rw [ltV_std]; rfl
  | weak k s l p c =>
    refine .inr (.inr (.inr (.inl ⟨k, term s, term l, term p, term c, ?_, ?_⟩)))
    · show pr 4 _ = pair (M := Std) (numV 4) _; rw [numV_std]; rfl
    · rw [relV_std]; rfl
  | reflect I φ =>
    refine .inr (.inr (.inr (.inr ⟨instance_ I, fact φ, ?_, rfl⟩)))
    show pr 5 _ = pair (M := Std) (numV 5) _; rw [numV_std]; rfl

/-- A fact stated before line `m` is known at `m`. -/
theorem known_of {lines : List Cert.Line} {m : Nat} {φ : Fact}
    (h : Cert.facts (lines.take m) φ) : Known (M := Std) (lst (lines.map line)) m (fact φ) := by
  unfold Cert.facts at h
  obtain ⟨j, hj, hφ⟩ := exists_index h
  simp only [List.length_map, List.length_take] at hj
  have hjm : j < m := by omega
  have hjl : j < lines.length := by omega
  refine ⟨j, below_std.mpr hjm, line lines[j], at_lst_map line lines hjl, ?_⟩
  have : lines[j].fact = φ := by simpa using hφ
  rw [← this]
  exact factOf_line _

/-- A fact stated in a list is a fact of the whole list. -/
theorem facts_of {lines : List Cert.Line} {φ : Fact} (h : Cert.facts lines φ) :
    Facts (M := Std) (lst (lines.map line)) (fact φ) := by
  refine ⟨lines.length, len_lst_map line lines, known_of (m := lines.length) ?_⟩
  rwa [List.take_length]

/-! ## Hypotheses, side conditions, premises and conclusions -/

theorem start_of {D : Diagram} {φ : Fact} (h : Free.Start D φ) :
    Start (M := Std) (diagram D) (fact φ) := by
  refine ⟨D.size, lst (D.atoms.map atom), rfl, ?_⟩
  cases h with
  | ordered i j hij hj =>
    refine .inl ⟨pr 1 i, pr 1 j, ?_, j, below_std.mpr hj, i, below_std.mpr hij, ?_, ?_⟩
    · rw [ltV_std]; rfl
    · rw [genV_std]
    · rw [genV_std]
  | relation e he =>
    have v := D.valid e he
    unfold Atom.Valid at v
    obtain ⟨idx, hidx, rfl⟩ := exists_index he
    refine .inr ⟨_, pr 1 D.atoms[idx].root, pr 1 D.atoms[idx].parent, pr 1 D.atoms[idx].child,
      ?_, _, len_lst_map atom D.atoms, idx, below_std.mpr hidx, _, at_lst_map atom D.atoms hidx,
      D.atoms[idx].layer, D.atoms[idx].root, D.atoms[idx].parent, D.atoms[idx].child, rfl,
      below_succ_std v.1, below_std.mpr v.2.1,
      below_std.mpr v.2.2, rfl, (genV_std _).symm, (genV_std _).symm, (genV_std _).symm⟩
    rw [relV_std]; rfl

theorem at_eq_get {I : Cert.Instance} {i : Nat} (h : i < I.f.length) : I.at_ i = I.f[i] := by
  simp [Cert.Instance.at_, h]

theorem at_f {I : Cert.Instance} {i : Nat} (h : i < I.f.length) :
    At (M := Std) (lst (I.f.map term)) i (term (I.at_ i)) := by
  rw [at_eq_get h]; exact at_lst_map term I.f h

theorem side_of {I : Cert.Instance} (h : I.Side) :
    Side (M := Std) I.size (lst (I.atoms.map atom)) I.cut I.K (lst (I.f.map term))
      (lst (I.needs.map topAtom)) := by
  obtain ⟨hcut, hlen, hatoms, hvalid, hlayer, hroot⟩ := h
  refine ⟨below_std.mpr hcut, ?_, ?_, ⟨_, len_lst_map atom I.atoms, ?_⟩,
    ⟨_, len_lst_map topAtom I.needs, ?_⟩⟩
  · rw [← hlen]; exact len_lst_map term I.f
  · rintro (i : Nat) hi
    exact ⟨_, at_lst_map term I.f (hlen ▸ below_std.mp hi)⟩
  · rintro (i : Nat) hi
    have hi := below_std.mp hi
    have v := hatoms _ (List.getElem_mem hi)
    unfold Atom.Valid at v
    exact ⟨_, at_lst_map atom I.atoms hi, I.atoms[i].layer, I.atoms[i].root, I.atoms[i].parent,
      I.atoms[i].child, rfl, below_succ_std v.1, below_std.mpr v.2.1,
      below_std.mpr v.2.2⟩
  · rintro (i : Nat) hi
    have hi := below_std.mp hi
    have hm := List.getElem_mem hi
    have v := hvalid _ hm
    unfold TopAtom.Valid at v
    exact ⟨_, at_lst_map topAtom I.needs hi, I.needs[i].layer, I.needs[i].root, I.needs[i].parent,
      rfl, below_succ_std v.1, below_std.mpr v.2,
      below_succ_std (hlayer _ hm),
      fun hK => below_std.mpr (hroot _ hm hK)⟩

theorem prem_of {I : Cert.Instance} (hs : I.Side) {lines : List Cert.Line} {m : Nat}
    (h : ∀ ψ, I.Premise ψ → Cert.facts (lines.take m) ψ) :
    Prem (M := Std) (lst (lines.map line)) m I.size (lst (I.atoms.map atom)) I.cut I.K
      (term I.theta) (term I.beta) (lst (I.f.map term)) (lst (I.needs.map topAtom)) := by
  obtain ⟨hcut, hlen, hatoms, hvalid, -, -⟩ := hs
  refine ⟨?_, ⟨_, len_lst_map atom I.atoms, ?_⟩, ?_, ?_, ⟨_, len_lst_map topAtom I.needs, ?_⟩,
    ⟨_, len_lst_map topAtom I.needs, ?_⟩⟩
  · rintro (j : Nat) hj (i : Nat) hi
    have hj := below_std.mp hj
    have hi := below_std.mp hi
    refine ⟨_, at_f (i := i) (by omega), _, at_f (i := j) (by omega), ?_⟩
    have := known_of (h _ (.ordered i j hi hj))
    rwa [fact, ← ltV_std] at this
  · rintro (idx : Nat) hidx
    have hidx := below_std.mp hidx
    have hm := List.getElem_mem hidx
    have v := hatoms _ hm
    unfold Atom.Valid at v
    refine ⟨_, at_lst_map atom I.atoms hidx, I.atoms[idx].layer, I.atoms[idx].root,
      I.atoms[idx].parent, I.atoms[idx].child, rfl, _, at_f (i := I.atoms[idx].root) (by omega), _,
      at_f (i := I.atoms[idx].parent) (by omega), _, at_f (i := I.atoms[idx].child) (by omega), ?_⟩
    have := known_of (h _ (.relation _ hm))
    rwa [fact, ← relV_std] at this
  · rintro (i : Nat) hi
    have hi := below_std.mp hi
    refine ⟨_, at_f (i := i) (by omega), ?_⟩
    have := known_of (h _ (.bounded i hi))
    rwa [fact, ← ltV_std] at this
  · refine ⟨_, at_f (i := I.cut) (by omega), ?_⟩
    have := known_of (h _ .top)
    rwa [fact, ← relV_std] at this
  · rintro (idx : Nat) hidx
    have hidx := below_std.mp hidx
    have hm := List.getElem_mem hidx
    have v := hvalid _ hm
    unfold TopAtom.Valid at v
    refine ⟨_, at_lst_map topAtom I.needs hidx, I.needs[idx].layer, I.needs[idx].root,
      I.needs[idx].parent, rfl, fun hK => ⟨_, at_f (i := I.needs[idx].root) (by omega), ?_⟩⟩
    have := known_of (h _ (.admissible _ hm hK))
    rwa [fact, ← ltV_std] at this
  · rintro (idx : Nat) hidx
    have hidx := below_std.mp hidx
    have hm := List.getElem_mem hidx
    have v := hvalid _ hm
    unfold TopAtom.Valid at v
    refine ⟨_, at_lst_map topAtom I.needs hidx, I.needs[idx].layer, I.needs[idx].root,
      I.needs[idx].parent, rfl, _, at_f (i := I.needs[idx].root) (by omega), _,
      at_f (i := I.needs[idx].parent) (by omega), ?_⟩
    have := known_of (h _ (.need _ hm))
    rwa [fact, ← relV_std] at this

theorem wit_of {I : Cert.Instance} (hs : I.Side) {i : Nat} (hi : i < I.size) :
    Wit (M := Std) (instance_ I) I.cut (lst (I.f.map term)) i (term (I.witness i)) := by
  by_cases h : i < I.cut
  · refine .inl ⟨below_std.mpr h, ?_⟩
    have : I.witness i = I.at_ i := by simp [Cert.Instance.witness, h]
    rw [this]; exact at_f (by rw [hs.2.1]; exact hi)
  · refine .inr ⟨fun h' => h (below_std.mp h'), ?_⟩
    rw [term_witness I h, witV_std]

theorem concl_of {I : Cert.Instance} (hs : I.Side) {φ : Fact} (h : I.Conclusion φ) :
    Concl (M := Std) (instance_ I) (fact φ) I.size (lst (I.atoms.map atom)) I.cut
      (lst (I.f.map term)) (lst (I.needs.map topAtom)) := by
  have hcut := hs.1
  have hlen := hs.2.1
  cases h with
  | ordered i j hij hj =>
    refine .inl ⟨_, _, ?_, j, below_std.mpr hj, i, below_std.mpr hij, wit_of hs (i := i) (by omega),
      wit_of hs hj⟩
    rw [fact, ltV_std]
  | relation e he =>
    have v := hs.2.2.1 e he
    unfold Atom.Valid at v
    obtain ⟨idx, hidx, rfl⟩ := exists_index he
    refine .inr (.inl ⟨_, _, _, _, ?_, _, len_lst_map atom I.atoms, idx, below_std.mpr hidx, _,
      at_lst_map atom I.atoms hidx, I.atoms[idx].layer, I.atoms[idx].root, I.atoms[idx].parent,
      I.atoms[idx].child, rfl, rfl, wit_of hs (i := I.atoms[idx].root) (by omega),
      wit_of hs (i := I.atoms[idx].parent) (by omega),
      wit_of hs (i := I.atoms[idx].child) (by omega)⟩)
    rw [fact, relV_std]
  | bounded i hi =>
    refine .inr (.inr (.inl ⟨_, _, ?_, ⟨i, below_std.mpr hi, wit_of hs hi⟩,
      at_f (i := I.cut) (by omega)⟩))
    rw [fact, ltV_std]
  | need d hd =>
    have v := hs.2.2.2.1 d hd
    unfold TopAtom.Valid at v
    obtain ⟨idx, hidx, rfl⟩ := exists_index hd
    refine .inr (.inr (.inr ⟨_, _, _, _, ?_, ⟨_, len_lst_map topAtom I.needs, idx,
      below_std.mpr hidx, _, at_lst_map topAtom I.needs hidx, I.needs[idx].layer,
      I.needs[idx].root, I.needs[idx].parent, rfl, rfl,
      wit_of hs (i := I.needs[idx].root) (by omega), wit_of hs (i := I.needs[idx].parent) (by omega)⟩,
      at_f (i := I.cut) (by omega)⟩))
    rw [fact, relV_std]

/-! ## Lines, lists of lines and steps -/

theorem just_of {D : Diagram} {lines : List Cert.Line} {m : Nat} {x : Cert.Line}
    (h : x.Justified D (Cert.facts (lines.take m))) :
    Just (M := Std) (diagram D) (lst (lines.map line)) m (line x) := by
  cases x with
  | hyp φ =>
    refine .inl ⟨fact φ, ?_, start_of h⟩
    show pr 1 _ = pair (M := Std) (numV 1) _; rw [numV_std]; rfl
  | trans a b c =>
    refine .inr (.inl ⟨term a, term b, term c, ?_, ?_, ?_⟩)
    · show pr 2 _ = pair (M := Std) (numV 2) _; rw [numV_std]; rfl
    · have := known_of h.1; rwa [fact, ← ltV_std] at this
    · have := known_of h.2; rwa [fact, ← ltV_std] at this
  | strict k i a b =>
    refine .inr (.inr (.inl ⟨k, term i, term a, term b, ?_, ?_⟩))
    · show pr 3 _ = pair (M := Std) (numV 3) _; rw [numV_std]; rfl
    · have := known_of h; rwa [fact, ← relV_std] at this
  | weak k s l p c =>
    refine .inr (.inr (.inr (.inl ⟨k, term s, term l, term p, term c, ?_, ?_, ?_⟩)))
    · show pr 4 _ = pair (M := Std) (numV 4) _; rw [numV_std]; rfl
    · have := known_of h.1; rwa [fact, ← ltV_std] at this
    · have := known_of h.2; rwa [fact, ← relV_std] at this
  | reflect I φ =>
    obtain ⟨hs, hp, hc⟩ := h
    refine .inr (.inr (.inr (.inr ⟨instance_ I, fact φ, ?_, _, _, _, _, _, _, _, _, rfl,
      side_of hs, prem_of hs hp, concl_of hs hc⟩)))
    show pr 5 _ = pair (M := Std) (numV 5) _; rw [numV_std]; rfl

/-- In a valid list, every line is justified by the lines before it. -/
theorem valid_getElem {D : Diagram} {l : List Cert.Line} (h : Cert.Valid D l) :
    ∀ n (hn : n < l.length), l[n].Justified D (Cert.facts (l.take n)) := by
  induction h with
  | nil => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | @snoc l x _ hx ih =>
    intro n hn
    rw [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · rw [List.getElem_append_left hn, List.take_append_of_le_length (Nat.le_of_lt hn)]
      exact ih n hn
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, List.take_left]
      exact hx

theorem valid_of {D : Diagram} {l : List Cert.Line} (h : Cert.Valid D l) :
    Valid (M := Std) (diagram D) (lst (l.map line)) := by
  refine ⟨l.length, len_lst_map line l, fun i hi => ?_⟩
  have hi := below_std.mp hi
  exact ⟨_, at_lst_map line l hi, just_of (valid_getElem h i hi)⟩

theorem label_eq {c : Cert.Step} {i : Nat} (h : i < c.labels.length) : c.label i = c.labels[i] := by
  simp [Cert.Step.label, h]

/-- The checker formula accepts the codes of an accepted certificate
(docs/task.md 1-3-2-2). -/
theorem accept_code {D D' : Diagram} {c : Cert.Step} (h : Cert.Accept D D' c) :
    Accept (M := Std) (diagram D) (diagram D') (step c) := by
  obtain ⟨hv, hD, hD', hlen, hord, hrel, hlast⟩ := h
  have lab : ∀ {i}, i < D'.size → At (M := Std) (lst (c.labels.map term)) i (term (c.label i)) := by
    intro i hi
    rw [label_eq (by omega)]; exact at_lst_map term c.labels (by omega)
  refine ⟨lst (c.lines.map line), lst (c.labels.map term), rfl, valid_of hv, D.size,
    lst (D.atoms.map atom), rfl, D'.size, lst (D'.atoms.map atom), rfl, below_std.mpr hD,
    below_std.mpr hD', ?_,
    ?_, ⟨_, len_lst_map atom D'.atoms, ?_⟩, ⟨D'.size - 1, below_std.mpr (by omega), ?_,
      D.size - 1, below_std.mpr (by omega), ?_, _, lab (i := D'.size - 1) (by omega), ?_⟩⟩
  · rw [← hlen]; exact len_lst_map term c.labels
  · rintro (j : Nat) hj (i : Nat) hi
    have hj := below_std.mp hj
    have hi := below_std.mp hi
    refine ⟨_, lab (i := i) (by omega), _, lab hj, ?_⟩
    have := facts_of (hord i j hi hj)
    rwa [fact, ← ltV_std] at this
  · rintro (idx : Nat) hidx
    have hidx := below_std.mp hidx
    have hm := List.getElem_mem hidx
    have v := D'.valid _ hm
    unfold Atom.Valid at v
    refine ⟨_, at_lst_map atom D'.atoms hidx, D'.atoms[idx].layer, D'.atoms[idx].root,
      D'.atoms[idx].parent, D'.atoms[idx].child, rfl, _, lab (i := D'.atoms[idx].root) (by omega), _,
      lab (i := D'.atoms[idx].parent) (by omega), _, lab (i := D'.atoms[idx].child) (by omega), ?_⟩
    have := facts_of (hrel _ hm)
    rwa [fact, ← relV_std] at this
  · show D'.size - 1 + 1 = D'.size; omega
  · show D.size - 1 + 1 = D.size; omega
  · have e : ltV (M := Std) (term (c.label (D'.size - 1))) (genV (D.size - 1)) =
        fact (.lt (c.label (D'.size - 1)) (.gen (D.size - 1))) := rfl
    exact e ▸ facts_of hlast

end OneYBounds.CheckStd
