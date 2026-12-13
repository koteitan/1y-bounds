import OneYBounds.Free

/-!
# Certificates for one step (E1)

A certificate for a step from a diagram `D` to a diagram `D'` is a list of
lines. Each line states one fact of the free frame and is justified by facts
of earlier lines, found by search, not by position. So the concatenation of
two valid lists is valid, and every derivation of `Free.Derives` turns into a
valid list.

* `Instance`: the data of one use of finite reflection, with its side
  conditions, premises and conclusions.
* `Line`, `Valid D`: the lines and the checker for a start diagram `D`.
* `Accept D D' c`: the list of `c` is valid and derives that the terms of `c`
  label `D'` with a last label below the last generator.
* `exists_accept`: every step `s ↦ s[N]` between nonempty sequences has an
  accepted certificate (docs/task.md 1-3-3-3-2).
-/

namespace OneYBounds.Cert

open OneY.RootIndexed OneY.Numeric
open Free (Term Fact)

/-- The data of one use of finite reflection. The labels of the diagram
`(size, atoms)` are listed in `f`. -/
structure Instance where
  size : Nat
  atoms : List Atom
  cut : Nat
  K : Nat
  theta : Term
  beta : Term
  f : List Term
  needs : List TopAtom

namespace Instance

variable (I : Instance)

/-- The `i`-th old label. -/
def at_ (i : Nat) : Term := I.f.getD i (.gen 0)

/-- The `i`-th label after reflection: old below `cut`, new from `cut` on. -/
def witness (i : Nat) : Term :=
  if i < I.cut then I.at_ i
  else .wit I.size I.atoms I.cut I.K I.theta I.beta I.f I.needs i

/-- The side conditions, decidable from the data. -/
def Side : Prop :=
  I.cut < I.size ∧ I.f.length = I.size ∧ (∀ e ∈ I.atoms, e.Valid I.size) ∧
    (∀ d ∈ I.needs, d.Valid I.size) ∧ (∀ d ∈ I.needs, d.layer ≤ I.K) ∧
    (∀ d ∈ I.needs, d.layer = I.K → d.root < I.cut)

/-- The premises: the old labels represent the diagram below `beta`, the top
fact, and the admissibility and the needs of the old labels. -/
inductive Premise : Fact → Prop where
  | ordered (i j : Nat) : i < j → j < I.size → Premise (.lt (I.at_ i) (I.at_ j))
  | relation (e : Atom) : e ∈ I.atoms →
      Premise (.rel e.layer (I.at_ e.root) (I.at_ e.parent) (I.at_ e.child))
  | bounded (i : Nat) : i < I.size → Premise (.lt (I.at_ i) I.beta)
  | top : Premise (.rel I.K I.theta (I.at_ I.cut) I.beta)
  | admissible (d : TopAtom) : d ∈ I.needs → d.layer = I.K →
      Premise (.lt (I.at_ d.root) I.theta)
  | need (d : TopAtom) : d ∈ I.needs →
      Premise (.rel d.layer (I.at_ d.root) (I.at_ d.parent) I.beta)

/-- The conclusions about the new labels. -/
inductive Conclusion : Fact → Prop where
  | ordered (i j : Nat) : i < j → j < I.size → Conclusion (.lt (I.witness i) (I.witness j))
  | relation (e : Atom) : e ∈ I.atoms →
      Conclusion (.rel e.layer (I.witness e.root) (I.witness e.parent) (I.witness e.child))
  | bounded (i : Nat) : i < I.size → Conclusion (.lt (I.witness i) (I.at_ I.cut))
  | need (d : TopAtom) : d ∈ I.needs →
      Conclusion (.rel d.layer (I.witness d.root) (I.witness d.parent) (I.at_ I.cut))

/-- The premises as a list. -/
def premiseList : List Fact :=
  ((List.range I.size).flatMap fun j => (List.range j).map fun i => .lt (I.at_ i) (I.at_ j)) ++
  I.atoms.map (fun e => .rel e.layer (I.at_ e.root) (I.at_ e.parent) (I.at_ e.child)) ++
  (List.range I.size).map (fun i => .lt (I.at_ i) I.beta) ++
  [.rel I.K I.theta (I.at_ I.cut) I.beta] ++
  (I.needs.filter (fun d => d.layer = I.K)).map (fun d => .lt (I.at_ d.root) I.theta) ++
  I.needs.map (fun d => .rel d.layer (I.at_ d.root) (I.at_ d.parent) I.beta)

theorem mem_premiseList {φ : Fact} : φ ∈ I.premiseList ↔ I.Premise φ := by
  constructor
  · intro h
    simp only [premiseList, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton, List.mem_filter, decide_eq_true_eq] at h
    rcases h with ((((⟨j, hj, i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) |
      ⟨d, ⟨hd, hK⟩, rfl⟩) | ⟨d, hd, rfl⟩
    · exact .ordered i j hi hj
    · exact .relation e he
    · exact .bounded i hi
    · exact .top
    · exact .admissible d hd hK
    · exact .need d hd
  · intro h
    simp only [premiseList, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton, List.mem_filter, decide_eq_true_eq]
    cases h with
    | ordered i j hi hj => exact .inl (.inl (.inl (.inl (.inl ⟨j, hj, i, hi, rfl⟩))))
    | relation e he => exact .inl (.inl (.inl (.inl (.inr ⟨e, he, rfl⟩))))
    | bounded i hi => exact .inl (.inl (.inl (.inr ⟨i, hi, rfl⟩)))
    | top => exact .inl (.inl (.inr rfl))
    | admissible d hd hK => exact .inl (.inr ⟨d, ⟨hd, hK⟩, rfl⟩)
    | need d hd => exact .inr ⟨d, hd, rfl⟩

end Instance

/-- A line states one fact and names the rule that justifies it. -/
inductive Line where
  | hyp (φ : Fact)
  | trans (a b c : Term)
  | strict (k : Nat) (i a b : Term)
  | weak (k : Nat) (small large p c : Term)
  | reflect (I : Instance) (φ : Fact)

namespace Line

/-- The fact a line states. -/
def fact : Line → Fact
  | .hyp φ => φ
  | .trans a _ c => .lt a c
  | .strict _ _ a b => .lt a b
  | .weak k small _ p c => .rel k small p c
  | .reflect _ φ => φ

/-- A line is justified by the start diagram `D` and the facts `known` so far. -/
def Justified (D : Diagram) (known : Fact → Prop) : Line → Prop
  | .hyp φ => Free.Start D φ
  | .trans a b c => known (.lt a b) ∧ known (.lt b c)
  | .strict k i a b => known (.rel k i a b)
  | .weak k small large p c => known (.lt small large) ∧ known (.rel k large p c)
  | .reflect I φ => I.Side ∧ (∀ ψ, I.Premise ψ → known ψ) ∧ I.Conclusion φ

theorem Justified.mono {D : Diagram} {known known' : Fact → Prop}
    (h : ∀ φ, known φ → known' φ) : {x : Line} → x.Justified D known → x.Justified D known'
  | .hyp _, j => j
  | .trans _ _ _, j => ⟨h _ j.1, h _ j.2⟩
  | .strict _ _ _ _, j => h _ j
  | .weak _ _ _ _ _, j => ⟨h _ j.1, h _ j.2⟩
  | .reflect _ _, j => ⟨j.1, fun ψ hψ => h _ (j.2.1 ψ hψ), j.2.2⟩

end Line

/-- The facts stated in a list of lines. -/
def facts (l : List Line) (φ : Fact) : Prop := φ ∈ l.map Line.fact

/-- The checker: every line is justified by the lines before it. -/
inductive Valid (D : Diagram) : List Line → Prop where
  | nil : Valid D []
  | snoc {l : List Line} {x : Line} : Valid D l → x.Justified D (facts l) → Valid D (l ++ [x])

theorem Valid.append {D : Diagram} {l₁ : List Line} (h₁ : Valid D l₁) :
    {l₂ : List Line} → Valid D l₂ → Valid D (l₁ ++ l₂) := by
  intro l₂ h₂
  induction h₂ with
  | nil => simpa using h₁
  | @snoc l x _ hx ih =>
    rw [← List.append_assoc]
    refine .snoc ih (hx.mono fun φ hφ => ?_)
    unfold facts at hφ ⊢
    rw [List.map_append]
    exact List.mem_append_right _ hφ

/-- A fact is certified when some valid list states it. -/
def Certified (D : Diagram) (φ : Fact) : Prop := ∃ l, Valid D l ∧ facts l φ

/-- Finitely many certified facts are stated in one valid list. -/
theorem collect {D : Diagram} :
    (fs : List Fact) → (∀ φ ∈ fs, Certified D φ) → ∃ l, Valid D l ∧ ∀ φ ∈ fs, facts l φ
  | [], _ => ⟨[], .nil, fun _ h => nomatch h⟩
  | φ :: fs, h => by
    obtain ⟨l₁, v₁, m₁⟩ := h φ (List.mem_cons_self ..)
    obtain ⟨l₂, v₂, m₂⟩ := collect fs fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
    refine ⟨l₁ ++ l₂, v₁.append v₂, fun ψ hψ => ?_⟩
    unfold facts at m₁ m₂ ⊢
    rw [List.map_append]
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact List.mem_append_left _ m₁
    · exact List.mem_append_right _ (m₂ ψ hψ)

/-- Appending a line justified by certified facts. -/
theorem certified_of {D : Diagram} (x : Line) (fs : List Fact) (hfs : ∀ φ ∈ fs, Certified D φ)
    (hx : ∀ l, (∀ φ ∈ fs, facts l φ) → x.Justified D (facts l)) : Certified D x.fact := by
  obtain ⟨l, v, m⟩ := collect fs hfs
  refine ⟨l ++ [x], .snoc v (hx l m), ?_⟩
  unfold facts
  simp

/-- The instance of a use of `Free.Derives.reflect`. -/
def ofFree (G : Diagram) (cut K : Nat) (theta beta : Term) (f : Nat → Term)
    (needs : List TopAtom) : Instance :=
  ⟨G.size, G.atoms, cut, K, theta, beta, (List.range G.size).map f, needs⟩

theorem ofFree_at {G : Diagram} {cut K : Nat} {theta beta : Term} {f : Nat → Term}
    {needs : List TopAtom} {i : Nat} (hi : i < G.size) :
    (ofFree G cut K theta beta f needs).at_ i = f i := by
  simp [ofFree, Instance.at_, hi]

theorem ofFree_witness {G : Diagram} {cut K : Nat} {theta beta : Term} {f : Nat → Term}
    {needs : List TopAtom} {i : Nat} (hi : i < G.size) :
    (ofFree G cut K theta beta f needs).witness i = Free.witness G cut K theta beta f needs i := by
  unfold Instance.witness Free.witness
  by_cases h : i < cut
  · simp only [ofFree] at h ⊢
    simp only [h, if_true]
    exact ofFree_at hi
  · simp only [ofFree] at h ⊢
    simp only [h, if_false]

/-- Every derivable fact is certified. -/
theorem certified {D : Diagram} {φ : Fact} (h : Free.Derives (Free.Start D) φ) :
    Certified D φ := by
  induction h with
  | hyp hφ =>
    exact certified_of (.hyp _) [] (fun _ h => nomatch h) fun _ _ => hφ
  | @trans a b c _ _ iab ibc =>
    exact certified_of (.trans a b c) [.lt a b, .lt b c] (by simp [iab, ibc])
      fun l m => ⟨m _ (by simp), m _ (by simp)⟩
  | @strict k i a b _ ih =>
    exact certified_of (.strict k i a b) [.rel k i a b] (by simp [ih])
      fun l m => m _ (by simp)
  | @weak k small large p c _ _ i1 i2 =>
    exact certified_of (.weak k small large p c) [.lt small large, .rel k large p c]
      (by simp [i1, i2]) fun l m => ⟨m _ (by simp), m _ (by simp)⟩
  | @reflect G cut K theta beta f needs φ' hcut _ _ _ _ hvalid hlayer hroot _ _ hφ
      iord irel ibound itop iadm ineeds =>
    let I := ofFree G cut K theta beta f needs
    have hsize : I.size = G.size := rfl
    have hat : ∀ {i}, i < G.size → I.at_ i = f i := fun hi => ofFree_at hi
    have hw : ∀ {i}, i < G.size → I.witness i = Free.witness G cut K theta beta f needs i :=
      fun hi => ofFree_witness hi
    have prem : ∀ ψ ∈ I.premiseList, Certified D ψ := by
      intro ψ hψ
      cases (I.mem_premiseList).mp hψ with
      | ordered i j hij hj =>
        rw [hat (by omega), hat hj]; exact iord i j hij hj
      | relation e he =>
        have v := G.valid e he
        unfold Atom.Valid at v
        rw [hat (by omega), hat (by omega), hat v.2.2]; exact irel e he
      | bounded i hi => rw [hat hi]; exact ibound i hi
      | top =>
        change Certified D (.rel K theta (I.at_ cut) beta)
        rw [hat hcut]; exact itop
      | admissible d hd hK =>
        have v := hvalid d hd
        unfold TopAtom.Valid at v
        rw [hat (by omega)]; exact iadm d hd hK
      | need d hd =>
        have v := hvalid d hd
        unfold TopAtom.Valid at v
        rw [hat (by omega), hat v.2]; exact ineeds d hd
    have side : I.Side := ⟨hcut, by simp [I, ofFree], G.valid, hvalid, hlayer, hroot⟩
    have concl : I.Conclusion φ' := by
      cases hφ with
      | ordered i j hij hj => rw [← hw (by omega), ← hw hj]; exact .ordered i j hij hj
      | relation e he =>
        have v := G.valid e he
        unfold Atom.Valid at v
        rw [← hw (by omega), ← hw (by omega), ← hw v.2.2]; exact .relation e he
      | bounded i hi => rw [← hw hi, ← hat hcut]; exact .bounded i hi
      | need d hd =>
        have v := hvalid d hd
        unfold TopAtom.Valid at v
        rw [← hw (by omega), ← hw v.2, ← hat hcut]; exact .need d hd
    exact certified_of (.reflect I φ') I.premiseList prem
      fun l m => ⟨side, fun ψ hψ => m ψ ((I.mem_premiseList).mpr hψ), concl⟩

/-- A certificate for a step: lines, and the terms that label the new diagram. -/
structure Step where
  lines : List Line
  labels : List Term

/-- The `i`-th label of the new diagram. -/
def Step.label (c : Step) (i : Nat) : Term := c.labels.getD i (.gen 0)

/-- The step checker: the lines are valid for `D`, and they derive that the
labels represent `D'` with a last label below the last generator of `D`. -/
def Accept (D D' : Diagram) (c : Step) : Prop :=
  Valid D c.lines ∧ 0 < D.size ∧ 0 < D'.size ∧ c.labels.length = D'.size ∧
    (∀ i j, i < j → j < D'.size → facts c.lines (.lt (c.label i) (c.label j))) ∧
    (∀ e ∈ D'.atoms,
      facts c.lines (.rel e.layer (c.label e.root) (c.label e.parent) (c.label e.child))) ∧
    facts c.lines (.lt (c.label (D'.size - 1)) (.gen (D.size - 1)))

/-- Every step between nonempty sequences has an accepted certificate. -/
theorem exists_accept (s : ZeroY.Expr) (hs : s.values ≠ []) (N : Nat)
    (hN : (expand s N).values ≠ []) :
    ∃ c, Accept (exprDiagram s) (exprDiagram (expand s N)) c := by
  obtain ⟨b, hb, hpos, f, hrep, hlast⟩ := Free.step s hs N hN
  let D := exprDiagram s
  let D' := exprDiagram (expand s N)
  let fs : List Fact :=
    ((List.range D'.size).flatMap fun j => (List.range j).map fun i => .lt (f i) (f j)) ++
    D'.atoms.map (fun e => .rel e.layer (f e.root) (f e.parent) (f e.child)) ++
    [.lt (f (D'.size - 1)) (.gen (s.values.length - 1))]
  have hfs : ∀ φ ∈ fs, Certified D φ := by
    intro φ hφ
    simp only [fs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at hφ
    rcases hφ with (⟨j, hj, i, hi, rfl⟩ | ⟨e, he, rfl⟩) | rfl
    · exact certified (hrep.ordered i j hi hj)
    · exact certified (hrep.relations e he)
    · rw [hlast]; exact certified hb
  obtain ⟨l, v, m⟩ := collect fs hfs
  let c : Step := ⟨l, (List.range D'.size).map f⟩
  have hl : ∀ {i}, i < D'.size → c.label i = f i := by
    intro i hi; simp [c, Step.label, hi]
  have hD : D.size = s.values.length := rfl
  have hD' : D'.size = (exprDiagram (expand s N)).size := rfl
  refine ⟨c, v, ?_, hpos, by simp [c, D'], ?_, ?_, ?_⟩
  · rw [hD]; exact List.length_pos_iff.mpr hs
  · intro i j hij hj
    rw [hl (by omega), hl hj]
    exact m _ (by simp only [fs, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_map]; exact .inl (.inl ⟨j, hj, i, hij, rfl⟩))
  · intro e he
    have hv := D'.valid e he
    unfold Atom.Valid at hv
    rw [hl (by omega), hl (by omega), hl hv.2.2]
    exact m _ (by simp only [fs, List.mem_append, List.mem_map]; exact .inl (.inr ⟨e, he, rfl⟩))
  · rw [hl (by omega), hD]
    exact m _ (List.mem_append_right _ (List.mem_singleton_self _))

end OneYBounds.Cert
