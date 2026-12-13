import OneYBounds.Rank

/-!
# The free frame and step (E1) of docs/plan.md

The one-step lemma `OneY.RootIndexed.expand_lastRepresentation_lower` of
koteitan/1y-wo-por holds for any labels `α` with an order `lt` and relations
`R` that satisfy four assumptions: transitivity, `R ⇒ lt`, weakening, and
finite reflection. It does not use well-foundedness.

This file builds a syntactic instance of those assumptions, the free frame.

* Labels are terms: the generators `gen i` of a starting representation, and
  the witness terms that one use of finite reflection introduces.
* The relations are the facts derivable by five rules: a hypothesis, the three
  closure rules, and finite reflection.

Applying the one-step lemma to the free frame gives, for every sequence `s`
and every `N`, terms that label the diagram of `s[N]` with a last label below
the last generator, together with derivations of the needed facts. These
derivations are the certificates of docs/plan.md §2.3. Inside a model of the
supply sentence the rules are sound, so a certificate transports a
representation of `s` to one of `s[N]` with a smaller last label.
-/

namespace OneYBounds.Free

open OneY.RootIndexed OneY.Numeric

/-- Labels of the free frame. `wit size atoms cut K theta beta f needs i` is
the `i`-th label of the representation that finite reflection gives for the
diagram `(size, atoms)` with the listed data. -/
inductive Term where
  | gen (i : Nat)
  | wit (size : Nat) (atoms : List Atom) (cut K : Nat) (theta beta : Term)
      (f : List Term) (needs : List TopAtom) (i : Nat)

/-- The atomic facts: `lt a b` and `rel k root parent child`. -/
inductive Fact where
  | lt (a b : Term)
  | rel (k : Nat) (root parent child : Term)

/-- The labels that one use of finite reflection gives: the old labels below
`cut`, and new witness terms from `cut` on. -/
def witness (G : Diagram) (cut K : Nat) (theta beta : Term) (f : Nat → Term)
    (needs : List TopAtom) (i : Nat) : Term :=
  if i < cut then f i
  else .wit G.size G.atoms cut K theta beta ((List.range G.size).map f) needs i

/-- The facts that one use of finite reflection concludes about its witness
labels `g`: they represent `G`, lie below `f cut`, and satisfy the needs with
top `f cut`. -/
inductive Conclusion (G : Diagram) (cut K : Nat) (theta beta : Term) (f : Nat → Term)
    (needs : List TopAtom) : Fact → Prop where
  | ordered (i j : Nat) : i < j → j < G.size →
      Conclusion G cut K theta beta f needs
        (.lt (witness G cut K theta beta f needs i) (witness G cut K theta beta f needs j))
  | relation (e : Atom) : e ∈ G.atoms →
      Conclusion G cut K theta beta f needs
        (.rel e.layer (witness G cut K theta beta f needs e.root)
          (witness G cut K theta beta f needs e.parent)
          (witness G cut K theta beta f needs e.child))
  | bounded (i : Nat) : i < G.size →
      Conclusion G cut K theta beta f needs
        (.lt (witness G cut K theta beta f needs i) (f cut))
  | need (d : TopAtom) : d ∈ needs →
      Conclusion G cut K theta beta f needs
        (.rel d.layer (witness G cut K theta beta f needs d.root)
          (witness G cut K theta beta f needs d.parent) (f cut))

/-- The facts derivable from the hypotheses `Hyp`. The premises of `reflect`
are those of `FiniteReflection` with the domain predicate taken to be true;
the admissibility of the needs is split into `hlayer`, `hroot` and `hadm`,
because the kernel does not accept `Derives` inside a disjunction. -/
inductive Derives (Hyp : Fact → Prop) : Fact → Prop where
  | hyp {φ : Fact} : Hyp φ → Derives Hyp φ
  | trans {a b c : Term} :
      Derives Hyp (.lt a b) → Derives Hyp (.lt b c) → Derives Hyp (.lt a c)
  | strict {k : Nat} {i a b : Term} : Derives Hyp (.rel k i a b) → Derives Hyp (.lt a b)
  | weak {k : Nat} {small large p c : Term} :
      Derives Hyp (.lt small large) → Derives Hyp (.rel k large p c) →
        Derives Hyp (.rel k small p c)
  | reflect (G : Diagram) (cut K : Nat) (theta beta : Term) (f : Nat → Term)
      (needs : List TopAtom) {φ : Fact}
      (hcut : cut < G.size)
      (hord : ∀ i j, i < j → j < G.size → Derives Hyp (.lt (f i) (f j)))
      (hrel : ∀ e ∈ G.atoms, Derives Hyp (.rel e.layer (f e.root) (f e.parent) (f e.child)))
      (hbound : ∀ i, i < G.size → Derives Hyp (.lt (f i) beta))
      (htop : Derives Hyp (.rel K theta (f cut) beta))
      (hvalid : ∀ d ∈ needs, d.Valid G.size)
      (hlayer : ∀ d ∈ needs, d.layer ≤ K)
      (hroot : ∀ d ∈ needs, d.layer = K → d.root < cut)
      (hadm : ∀ d ∈ needs, d.layer = K → Derives Hyp (.lt (f d.root) theta))
      (hneeds : ∀ d ∈ needs, Derives Hyp (.rel d.layer (f d.root) (f d.parent) beta))
      (hφ : Conclusion G cut K theta beta f needs φ) : Derives Hyp φ

section Frame

/-- The order of the free frame. -/
def Lt (Hyp : Fact → Prop) (a b : Term) : Prop := Derives Hyp (.lt a b)

/-- The relation of the free frame. -/
def Rel (Hyp : Fact → Prop) (k : Nat) (a b c : Term) : Prop := Derives Hyp (.rel k a b c)

/-- The domain predicate of the free frame is true. -/
def Dom (_ : Term) : Prop := True

theorem lt_trans (Hyp : Fact → Prop) {a b c : Term} : Lt Hyp a b → Lt Hyp b c → Lt Hyp a c :=
  fun h g => Derives.trans h g

theorem rel_lt (Hyp : Fact → Prop) {k : Nat} {i a b : Term} : Rel Hyp k i a b → Lt Hyp a b :=
  fun h => Derives.strict h

theorem rel_weak (Hyp : Fact → Prop) {k : Nat} {small large p c : Term} :
    Lt Hyp small large → Rel Hyp k large p c → Rel Hyp k small p c :=
  fun h g => Derives.weak h g

/-- The free frame satisfies finite reflection: the witness terms are the new labels. -/
theorem finiteReflection (Hyp : Fact → Prop) : FiniteReflection (Lt Hyp) Dom (Rel Hyp) := by
  intro G cut K theta beta f needs hcut hrep _ hbound htop hvalid hadm hneeds
  have hlayer : ∀ d ∈ needs, d.layer ≤ K := by
    intro d hd
    rcases hadm d hd with h | ⟨h, _⟩ <;> omega
  have hroot : ∀ d ∈ needs, d.layer = K → d.root < cut := by
    intro d hd hK
    rcases hadm d hd with h | ⟨_, h, _⟩
    · omega
    · exact h
  have hlt : ∀ d ∈ needs, d.layer = K → Derives Hyp (.lt (f d.root) theta) := by
    intro d hd hK
    rcases hadm d hd with h | ⟨_, _, h⟩
    · omega
    · exact h
  have rule : ∀ {φ}, Conclusion G cut K theta beta f needs φ → Derives Hyp φ :=
    fun hφ => Derives.reflect G cut K theta beta f needs hcut hrep.ordered hrep.relations
      hbound htop hvalid hlayer hroot hlt hneeds hφ
  refine ⟨witness G cut K theta beta f needs, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun i j hij hj => rule (.ordered i j hij hj)
  · exact fun e he => rule (.relation e he)
  · intro i hi
    simp [witness, hi]
  · exact fun i hi => rule (.bounded i hi)
  · exact fun d hd => rule (.need d hd)

end Frame

/-- The hypotheses of a step: the generators label the diagram `G`. -/
inductive Start (G : Diagram) : Fact → Prop where
  | ordered (i j : Nat) : i < j → j < G.size → Start G (.lt (.gen i) (.gen j))
  | relation (e : Atom) : e ∈ G.atoms →
      Start G (.rel e.layer (.gen e.root) (.gen e.parent) (.gen e.child))

theorem start_representation (G : Diagram) :
    Representation (Lt (Start G)) Dom (Rel (Start G)) G Term.gen where
  domain _ _ := trivial
  ordered i j hij hj := Derives.hyp (Start.ordered i j hij hj)
  relations e he := Derives.hyp (Start.relation e he)

/-- Step (E1) in the free frame. For every nonempty sequence `s` and every `N`
with `s[N]` nonempty, there are terms labelling the diagram of `s[N]` whose
last label is below the last generator, with all facts derivable from the
generators labelling the diagram of `s`. -/
theorem step (s : ZeroY.Expr) (hs : s.values ≠ []) (N : Nat)
    (hN : (expand s N).values ≠ []) :
    ∃ b, Lt (Start (exprDiagram s)) b (.gen (s.values.length - 1)) ∧
      LastRepresentation (Lt (Start (exprDiagram s))) Dom (Rel (Start (exprDiagram s)))
        (exprDiagram (expand s N)) b := by
  have hRep : LastRepresentation (Lt (Start (exprDiagram s))) Dom (Rel (Start (exprDiagram s)))
      (exprDiagram s) (.gen (s.values.length - 1)) :=
    ⟨List.length_pos_iff.mpr hs, Term.gen, start_representation _, rfl⟩
  exact expand_lastRepresentation_lower (Lt (Start (exprDiagram s))) Dom
    (Rel (Start (exprDiagram s))) (lt_trans _) (rel_lt _) (rel_weak _)
    (finiteReflection _) s N _ hRep (List.length_pos_iff.mpr hN)

end OneYBounds.Free
