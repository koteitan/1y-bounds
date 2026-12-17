/-
Adapted from koteitan/wy-wo-por, OmegaY/Official/Descent.lean, revision
6db72e0372aa5af7d639f96efed1d483bd70372e (Apache-2.0).
Changes: the labels below `ω₁` and the relation `KeyReflection.R` are replaced by the labels
and the band-0 relation of a finite-band model `W : Bands (D + 1) 1 X` of
Phyrion1343/WO-PTO-Lean. A representation has no `ω₁` bound. Weakening needs the weaker key
to be sorted (`WyPto.Band.atoms_sorted`). The statements that do not mention labels are
used from `OmegaY.Official.Descent` unchanged.
-/
import WyPto.Band.Splice

/-!
# The descent of the official expansion in a finite-band model

A representation of `s` in a model `W : Bands (D + 1) 1 X` is a strictly increasing labelling
of the columns of `M(s)` in `X` under which every leg atom holds in band 0. If the splice
classification `classifiedB s n D` holds (proved in `OmegaY.Official.Recon.FinalStageF`),
a representation of `s` gives a representation of `s[n]` whose labels are below the last label
of `s`.
-/

namespace WyPto.Band.Descent

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Reserve OmegaY.PTO WyPto.Band
open OmegaY.Official.Descent hiding typedAtom typedAtoms typedTop mem_typedAtoms typedAtom_mem
  mem_typedTops Rep rep_exists holds_of_keyLe descent_delete atom_ext resF resT resControl resG
  resN lowLabels zeroLabels InputFacts resF_holds resT_holds resControl_holds zero_labels_source
  initial_state block_covered block_keys block_class descent_splice descent eval_tmpl_width L

variable {X : Type} [LinearOrder X]

/-- Evaluation does not depend on the width when the labels agree. -/
theorem eval_tmpl_width {m n n' : Nat} {K : RawKey} (hK : Below n K)
    (f : Fin n → X) (g : Fin n' → X) (hle : n ≤ n')
    (hfg : ∀ i : Fin n, g ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = f i) :
    Keys.eval (tmpl m n K) f = Keys.eval (tmpl m n' K) g := by
  rw [← relabel_tmpl_id (m := m) hK (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) (fun _ => rfl)]
  exact (Keys.eval_relabel_of_labels _ _ f g hfg).symm

/-! ## Typed atoms -/

/-- The typed internal atom of a raw atom at width `n`, if its columns fit. -/
def typedAtom (m n : Nat) (a : RawAtom) : Option (Splice.Atom (Label := X) m n) :=
  if h : a.parent < a.child ∧ a.child < n then
    some { key := tmpl m n a.key, parent := ⟨a.parent, by omega⟩, child := ⟨a.child, h.2⟩,
           parent_lt_child := h.1 }
  else none

def typedAtoms (m n : Nat) (A : List RawAtom) : List (Splice.Atom (Label := X) m n) :=
  A.filterMap (typedAtom m n)

/-- The typed top atom (child replaced by the external top) at width `n`. -/
def typedTop (m n : Nat) (a : RawAtom) : Option (Splice.TopAtom (Label := X) m n) :=
  if h : a.parent < n then some { key := tmpl m n a.key, parent := ⟨a.parent, h⟩ } else none

theorem mem_typedAtoms {m n : Nat} {A : List RawAtom} {e : Splice.Atom (Label := X) m n}
    (he : e ∈ typedAtoms m n A) :
    ∃ a ∈ A, e.parent.val = a.parent ∧ e.child.val = a.child ∧ e.key = tmpl m n a.key := by
  simp only [typedAtoms, List.mem_filterMap] at he
  obtain ⟨a, ha, hsome⟩ := he
  unfold typedAtom at hsome
  split at hsome
  · simp only [Option.some.injEq] at hsome
    subst hsome
    exact ⟨a, ha, rfl, rfl, rfl⟩
  · exact absurd hsome (by simp)

theorem typedAtom_mem {m n : Nat} {A : List RawAtom} {a : RawAtom} (ha : a ∈ A)
    (h : a.parent < a.child ∧ a.child < n) :
    ({ key := tmpl m n a.key, parent := ⟨a.parent, by omega⟩, child := ⟨a.child, h.2⟩,
       parent_lt_child := h.1 } : Splice.Atom (Label := X) m n) ∈ typedAtoms m n A := by
  simp only [typedAtoms, List.mem_filterMap]
  exact ⟨a, ha, by simp [typedAtom, h]⟩

theorem mem_typedTops {m n : Nat} {A : List RawAtom} {p : RawAtom → Bool}
    {e : Splice.TopAtom (Label := X) m n}
    (he : e ∈ A.filterMap (fun a => if p a then typedTop m n a else none)) :
    ∃ a ∈ A, p a = true ∧ e.parent.val = a.parent ∧ e.key = tmpl m n a.key := by
  simp only [List.mem_filterMap] at he
  obtain ⟨a, ha, hsome⟩ := he
  by_cases hp : p a = true
  · simp only [hp, if_true, typedTop] at hsome
    split at hsome
    · simp only [Option.some.injEq] at hsome
      subst hsome
      exact ⟨a, ha, hp, rfl, rfl⟩
    · exact absurd hsome (by simp)
  · simp [hp] at hsome

/-! ## Representations -/

/-- A representation of `s` in the model `W`: strictly increasing labels under which every
leg atom of `M(s)` holds in band 0. -/
structure Rep {D : Nat} (W : Bands (D + 1) 1 X) (s : List Nat) where
  f : Fin s.length → X
  mono : StrictMono f
  holds : InternalHolds W (typedAtoms (D + 1) s.length (atomsOf s D)) f

/-! ## Facts read from the checks -/

/-- The leg atoms of `s` hold under a representation, in raw form. -/
theorem Rep.holds_raw {D : Nat} {W : Bands (D + 1) 1 X} {s : List Nat} {M : Mountain} (old : Rep W s)
    (hM : Canonical.build s = .ok M) {a : RawAtom} (ha : a ∈ atoms M D)
    (h : a.parent < a.child ∧ a.child < s.length) :
    W.R 0 (Keys.eval (tmpl (D + 1) s.length a.key) old.f)
      (old.f ⟨a.parent, by omega⟩) (old.f ⟨a.child, h.2⟩) := by
  have hmem : a ∈ atomsOf s D := by simp [atomsOf, hM, ha]
  exact old.holds _ (typedAtom_mem hmem h)

/-- A weaker key with the same endpoints holds, at any width that contains both keys, if the
weaker key is sorted and bounded by the parent. -/
theorem holds_of_keyLe {D n : Nat} (W : Bands (D + 1) 1 X) {f : Fin n → X} (hf : StrictMono f)
    {a b : RawKey} (ha : Below n a) (hb : Below n b) (hab : keyLe (D + 1) a b = true)
    {p : Fin n} {c : X} (hS : Sorted a) (hpa : Below (p.val + 1) a)
    (h : W.R 0 (Keys.eval (tmpl (D + 1) n b) f) (f p) c) :
    W.R 0 (Keys.eval (tmpl (D + 1) n a) f) (f p) c :=
  W.weaken h (fits_of_tfit (tfit_tmpl hS hpa p.isLt) hf)
    (Keys.eval_le_of_template_le _ _ f hf (templateKey_le_of_keyLe ha hb hab))

/-! ## Deletion -/

/-- If `t` has one column less than `s` and every leg atom of `t` is weaker than a leg
atom of `s` with the same endpoints, the restricted labels represent `t`. -/
theorem descent_delete {D : Nat} {W : Bands (D + 1) 1 X} {s t : List Nat} {M MO : Mountain}
    (hM : Canonical.build s = .ok M) (hMO : Canonical.build t = .ok MO)
    (hlen : t.length + 1 = s.length)
    (hwfS : ∀ a ∈ atoms M D, wellFormed D M.size a = true)
    (hwfO : ∀ a ∈ atoms MO D, wellFormed D MO.size a = true)
    (hbase : ∀ e ∈ atoms MO D, baseOK D (atoms M D) e = true) (old : Rep W s) :
    ∃ new : Rep W t, ∀ i, new.f i < old.f ⟨s.length - 1, by omega⟩ := by
  have hsM : M.size = s.length := Canonical.build_size hM
  have hsO : MO.size = t.length := Canonical.build_size hMO
  let g : Fin t.length → X := fun i => old.f ⟨i.val, by omega⟩
  have hg : StrictMono g := fun i j hij => old.mono (show i.val < j.val from hij)
  refine ⟨⟨g, hg, ?_⟩, fun i => old.mono (show i.val < s.length - 1 by omega)⟩
  intro e he
  have heO : e ∈ typedAtoms (D + 1) t.length (atoms MO D) := by simpa [atomsOf, hMO] using he
  obtain ⟨a, ha, hp, hc, hk⟩ := mem_typedAtoms heO
  obtain ⟨hpa, hca, hKa⟩ := wellFormed_spec (hwfO a ha)
  obtain ⟨b, hb, hbp, hbc, hab⟩ := baseOK_spec (hbase a ha)
  obtain ⟨hpb, hcb, hKb⟩ := wellFormed_spec (hwfS b hb)
  have hold := old.holds_raw hM hb ⟨hpb, by omega⟩
  have hBa : Below s.length a.key := hKa.mono (by omega)
  have hBb : Below s.length b.key := hKb.mono (by omega)
  have hw := holds_of_keyLe W old.mono hBa hBb hab (atoms_sorted MO D a ha)
    (show Below (b.parent + 1) a.key by rw [hbp]; exact hKa) hold
  have heval : Keys.eval (tmpl (D + 1) t.length a.key) g =
      Keys.eval (tmpl (D + 1) s.length a.key) old.f :=
    eval_tmpl_width (hKa.mono (by omega)) g old.f (by omega) (fun _ => rfl)
  change W.R 0 (Keys.eval e.key g) (g e.parent) (g e.child)
  rw [hk, heval]
  have hpe : g e.parent = old.f ⟨b.parent, by omega⟩ := by
    change old.f _ = _; congr 1; exact Fin.ext (by simp [hp, hbp])
  have hce : g e.child = old.f ⟨b.child, by omega⟩ := by
    change old.f _ = _; congr 1; exact Fin.ext (by simp [hc, hbc])
  rw [hpe, hce]
  exact hw

/-! ## Block columns -/

theorem atom_ext {m n : Nat} {e e' : Splice.Atom (Label := X) m n} (hk : e.key = e'.key)
    (hp : e.parent = e'.parent) (hc : e.child = e'.child) : e = e' := by
  cases e; cases e'
  simp only at hk hp hc
  subst hk hp hc
  rfl

/-! ## The data of the iterated splice -/

section Splice

variable (D x y : Nat) (hRoot : y < x) (Es EO : List RawAtom) (Kc : RawKey)

/-- The internal reserve: the leg atoms of `s` below the last column. -/
def resF : List (Splice.Atom (Label := X) (D + 1) x) := typedAtoms (D + 1) x Es

/-- The virtual reserve: the leg atoms of `s` into the last column, as top atoms. -/
def resT : List (Splice.TopAtom (Label := X) (D + 1) x) :=
  Es.filterMap fun a => if a.child == x then typedTop (D + 1) x a else none

/-- The control: the key `Kc` from the root column. -/
def resControl : Splice.TopAtom (Label := X) (D + 1) x := ⟨tmpl (D + 1) x Kc, ⟨y, hRoot⟩⟩

/-- The graph after `b` blocks: the leg atoms of `s[n]` below `x + b w`. -/
def resG (b : Nat) : List (Splice.Atom (Label := X) (D + 1) (Splice.blockWidth x y b)) :=
  typedAtoms (D + 1) (Splice.blockWidth x y b) EO

/-- The seam demands of block `b`. -/
def resN (b : Nat) : List (Splice.TopAtom (Label := X) (D + 1) (Splice.blockWidth x y b)) :=
  EO.filterMap fun a =>
    if (a.child == Splice.blockWidth x y b && seamOK D y (x - y) x b Es Kc a) then
      typedTop (D + 1) (Splice.blockWidth x y b) a
    else none

end Splice

/-! ## The initial state -/

/-- The labels of the first `x` columns. -/
def lowLabels {x : Nat} (f : Fin (x + 1) → X) : Fin x → X := fun i => f ⟨i.val, by omega⟩

/-- The labels of the zero-block graph. -/
def zeroLabels {x : Nat} (y : Nat) (f : Fin (x + 1) → X) : Fin (Splice.blockWidth x y 0) → X :=
  fun i => f ⟨i.val, by have := i.isLt; simp only [Splice.blockWidth] at this; omega⟩

/-- The facts about the input that the initial state reads. -/
structure InputFacts {D : Nat} (W : Bands (D + 1) 1 X) (x : Nat) (Es : List RawAtom) (f : Fin (x + 1) → X) : Prop where
  mono : StrictMono f
  wf : ∀ a ∈ Es, wellFormed D (x + 1) a = true
  hold : ∀ a ∈ Es, ∀ h : a.parent < a.child ∧ a.child < x + 1,
    W.R 0 (Keys.eval (tmpl (D + 1) (x + 1) a.key) f)
      (f ⟨a.parent, by omega⟩) (f ⟨a.child, h.2⟩)

theorem InputFacts.low_eval {D x : Nat} {W : Bands (D + 1) 1 X} {Es : List RawAtom} {f : Fin (x + 1) → X}
    (hI : InputFacts W x Es f) {a : RawAtom} (ha : a ∈ Es) :
    Keys.eval (tmpl (D + 1) x a.key) (lowLabels f) =
      Keys.eval (tmpl (D + 1) (x + 1) a.key) f := by
  obtain ⟨hpa, hca, hKa⟩ := wellFormed_spec (hI.wf a ha)
  exact eval_tmpl_width (hKa.mono (by omega)) (lowLabels f) f (by omega) (fun _ => rfl)

theorem resF_holds {D x : Nat} {W : Bands (D + 1) 1 X} {Es : List RawAtom} {f : Fin (x + 1) → X}
    (hI : InputFacts W x Es f) :
    InternalHolds W
      (resF D x Es) (lowLabels f) := by
  intro e he
  obtain ⟨a, ha, hp, hc, hk⟩ := mem_typedAtoms he
  obtain ⟨hpa, hca, _⟩ := wellFormed_spec (hI.wf a ha)
  have hold := hI.hold a ha ⟨hpa, by omega⟩
  change W.R 0 (Keys.eval e.key (lowLabels f)) (lowLabels f e.parent)
    (lowLabels f e.child)
  rw [hk, hI.low_eval ha]
  have hpe : lowLabels f e.parent = f ⟨a.parent, by omega⟩ := by
    simp only [lowLabels]; congr 1; exact Fin.ext (by simp [hp])
  have hce : lowLabels f e.child = f ⟨a.child, by omega⟩ := by
    have := e.child.isLt
    simp only [lowLabels]; congr 1; exact Fin.ext (by simp [hc])
  rw [hpe, hce]
  exact hold

theorem resT_holds {D x : Nat} {W : Bands (D + 1) 1 X} {Es : List RawAtom} {f : Fin (x + 1) → X}
    (hI : InputFacts W x Es f) :
    TopHolds W
      (resT D x Es) (lowLabels f) (f ⟨x, by omega⟩) := by
  intro e he
  obtain ⟨a, ha, hax, hp, hk⟩ := mem_typedTops he
  simp only [beq_iff_eq] at hax
  obtain ⟨hpa, _, _⟩ := wellFormed_spec (hI.wf a ha)
  have hold := hI.hold a ha ⟨hpa, by omega⟩
  change W.R 0 (Keys.eval e.key (lowLabels f)) (lowLabels f e.parent) _
  rw [hk, hI.low_eval ha]
  have hpe : lowLabels f e.parent = f ⟨a.parent, by omega⟩ := by
    simp only [lowLabels]; congr 1; exact Fin.ext (by simp [hp])
  have hce : f ⟨x, by omega⟩ = f ⟨a.child, by omega⟩ := by congr 1; exact Fin.ext (by simp [hax])
  rw [hpe, hce]
  exact hold

theorem resControl_holds {D x y : Nat} {W : Bands (D + 1) 1 X} (hRoot : y < x) {Es : List RawAtom} {Kc : RawKey}
    {f : Fin (x + 1) → X} (hI : InputFacts W x Es f)
    (hctl : ∃ a ∈ Es, a.parent = y ∧ a.child = x ∧ a.key = Kc) :
    W.R 0 (Keys.eval (resControl (X := X) D x y hRoot Kc).key (lowLabels f))
      (lowLabels f (resControl (X := X) D x y hRoot Kc).parent) (f ⟨x, by omega⟩) := by
  obtain ⟨a, ha, hay, hax, hak⟩ := hctl
  subst hak
  obtain ⟨hpa, _, _⟩ := wellFormed_spec (hI.wf a ha)
  have hold := hI.hold a ha ⟨hpa, by omega⟩
  change W.R 0 (Keys.eval (tmpl (D + 1) x a.key) (lowLabels f))
    (lowLabels f ⟨y, hRoot⟩) _
  rw [hI.low_eval ha]
  have hpe : lowLabels f ⟨y, hRoot⟩ = f ⟨a.parent, by omega⟩ := by
    simp only [lowLabels]; congr 1; exact Fin.ext (by simp [hay])
  have hce : f ⟨x, by omega⟩ = f ⟨a.child, by omega⟩ := by congr 1; exact Fin.ext (by simp [hax])
  rw [hpe, hce]
  exact hold

theorem zero_labels_source {x y : Nat} (hRoot : y < x) (f : Fin (x + 1) → X) (i : Fin x) :
    zeroLabels y f (Splice.blockSource hRoot 0 i) = lowLabels f i := by
  simp only [zeroLabels, lowLabels]
  congr 1
  exact Fin.ext (by simp [Splice.blockSource_zero])

theorem initial_state {D x y : Nat} {W : Bands (D + 1) 1 X} (hRoot : y < x) {Es EO : List RawAtom} {Kc : RawKey}
    {f : Fin (x + 1) → X} (hI : InputFacts W x Es f)
    (hctl : ∃ a ∈ Es, a.parent = y ∧ a.child = x ∧ a.key = Kc)
    (hwfO : ∀ a ∈ EO, a.child < x → Below (a.parent + 1) a.key)
    (hsO : ∀ a ∈ EO, Sorted a.key)
    (hcls : Classified D x y Es EO Kc) :
    ReservoirState (W := W) (resG D x y EO 0)
      ((resF D x Es).map (Splice.mapAtom (Splice.blockSource hRoot 0)
        (Splice.blockSource_strictMono hRoot 0)))
      ((resT D x Es).map (Splice.mapTop (Splice.blockSource hRoot 0)))
      (Splice.mapTop (Splice.blockSource hRoot 0) (resControl D x y hRoot Kc))
      (zeroLabels y f) (f ⟨x, by omega⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hI.mono (show i.val < j.val from hij)
  · intro i
    have := i.isLt
    simp only [Splice.blockWidth] at this
    exact hI.mono (show i.val < x by simpa using this)
  · intro e he
    obtain ⟨a, ha, hp, hc, hk⟩ := mem_typedAtoms he
    have hcx : a.child < x := by
      have := e.child.isLt; simp only [Splice.blockWidth] at this; omega
    have hc' := hcls a ha
    simp only [hcx, if_true] at hc'
    obtain ⟨b, hb, hbp, hbc, hab⟩ := baseOK_spec hc'
    obtain ⟨hpb, hcb, hKb⟩ := wellFormed_spec (hI.wf b hb)
    have hpa : a.parent < a.child := by
      have := e.parent_lt_child; rw [Fin.lt_def, hp, hc] at this; exact this
    have hKa : Below (a.parent + 1) a.key := hwfO a ha hcx
    have hold := hI.hold b hb ⟨hpb, hcb⟩
    have hw := holds_of_keyLe W hI.mono (hKa.mono (by omega)) (hKb.mono (by omega)) hab (hsO a ha)
      (show Below (b.parent + 1) a.key by rw [hbp]; exact hKa) hold
    have heval : Keys.eval (tmpl (D + 1) (Splice.blockWidth x y 0) a.key) (zeroLabels y f) =
        Keys.eval (tmpl (D + 1) (x + 1) a.key) f :=
      eval_tmpl_width (hKa.mono (by simp only [Splice.blockWidth]; omega)) _ f
        (by simp only [Splice.blockWidth]; omega) (fun _ => rfl)
    change W.R 0 (Keys.eval e.key (zeroLabels y f))
      (zeroLabels y f e.parent) (zeroLabels y f e.child)
    rw [hk, heval]
    have hpe : zeroLabels y f e.parent = f ⟨b.parent, by omega⟩ := by
      simp only [zeroLabels]; congr 1; exact Fin.ext (by simp [hp, hbp])
    have hce : zeroLabels y f e.child = f ⟨b.child, by omega⟩ := by
      simp only [zeroLabels]; congr 1; exact Fin.ext (by simp [hc, hbc])
    rw [hpe, hce]
    exact hw
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact holds_map _ _ e' (lowLabels f) (zeroLabels y f)
      (zero_labels_source hRoot f) (resF_holds hI e' he')
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact top_holds_map _ e' (lowLabels f) (zeroLabels y f)
      (zero_labels_source hRoot f) (resT_holds hI e' he')
  · exact top_holds_map _ _ (lowLabels f) (zeroLabels y f)
      (zero_labels_source hRoot f) (resControl_holds hRoot hI hctl)

/-! ## One block -/

theorem block_covered {D x y : Nat} (hRoot : y < x) {Es EO : List RawAtom} {Kc : RawKey}
    (hwfS : ∀ a ∈ Es, wellFormed D (x + 1) a = true)
    (hwfO : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child) (b : Nat) :
    Splice.DemandCovered ((resT (X := X) D x Es).map (Splice.mapTop (Splice.blockSource hRoot b)))
      (resN D x y Es EO Kc b) := by
  intro d hd
  obtain ⟨a, ha, hpa, hp, hk⟩ := mem_typedTops hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hpa
  obtain ⟨hac, hseam⟩ := hpa
  obtain ⟨_, _, c, hc, hcx, hcp, hck⟩ := seamOK_spec hseam
  obtain ⟨hpc, _, hKc⟩ := wellFormed_spec (hwfS c hc)
  have hcpx : c.parent < x := by omega
  let t0 : Splice.TopAtom (Label := X) (D + 1) x := ⟨tmpl (D + 1) x c.key, ⟨c.parent, hcpx⟩⟩
  have ht0 : t0 ∈ resT D x Es := by
    simp only [resT, List.mem_filterMap]
    exact ⟨c, hc, by simp [hcx, typedTop, hcpx, t0]⟩
  refine ⟨Splice.mapTop (Splice.blockSource hRoot b) t0, List.mem_map.mpr ⟨t0, ht0, rfl⟩, ?_, ?_⟩
  · apply Fin.ext
    change d.parent.val = (Splice.blockSource hRoot b ⟨c.parent, hcpx⟩).val
    rw [hp, blockSource_val]
    exact hcp.symm
  · obtain ⟨hKa, hpca⟩ := hwfO a ha
    change Keys.templateKey d.key ≤
      Keys.templateKey (Keys.relabel (tmpl (D + 1) x c.key) (Splice.blockSource hRoot b))
    rw [hk, relabel_source hRoot b (hKc.mono (by omega))]
    apply templateKey_le_of_keyLe (hKa.mono (by omega))
    · apply below_mapKey (hKc.mono (show c.parent + 1 ≤ x by omega))
      intro v hv
      apply mapColumn_lt
      rw [bw_eq]
      have : b * (x - y) ≥ 0 := Nat.zero_le _
      omega
    · exact hck

theorem block_keys {D x y : Nat} (hRoot : y < x) {Es EO : List RawAtom} {Kc : RawKey}
    (hKc : Below x Kc) (hwfO : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child)
    (b : Nat) :
    ∀ d ∈ resN (X := X) D x y Es EO Kc b, Keys.templateKey d.key <
      Keys.templateKey (Splice.mapTop (Splice.blockSource hRoot b)
        (resControl (X := X) D x y hRoot Kc)).key := by
  intro d hd
  obtain ⟨a, ha, hpa, _, hk⟩ := mem_typedTops hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hpa
  obtain ⟨hac, hseam⟩ := hpa
  obtain ⟨_, hlt, _⟩ := seamOK_spec hseam
  obtain ⟨hKa, hpca⟩ := hwfO a ha
  change Keys.templateKey d.key <
    Keys.templateKey (Keys.relabel (tmpl (D + 1) x Kc) (Splice.blockSource hRoot b))
  rw [hk, relabel_source hRoot b hKc]
  apply templateKey_lt_of_keyLt (hKa.mono (by omega))
  · apply below_mapKey hKc
    intro v hv
    apply mapColumn_lt
    rw [bw_eq]
    omega
  · exact hlt

theorem block_class {D x y : Nat} (hRoot : y < x) {Es EO : List RawAtom} {Kc : RawKey}
    (hwfS : ∀ a ∈ Es, wellFormed D (x + 1) a = true)
    (hwfO : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child)
    (hcls : Classified D x y Es EO Kc) (b : Nat) :
    Splice.BlockReservoirGeometry hRoot b (resG (X := X) D x y EO b)
      ((resF D x Es).map (Splice.mapAtom (Splice.blockSource hRoot b)
        (Splice.blockSource_strictMono hRoot b)))
      (resN D x y Es EO Kc b) (resG D x y EO (b + 1)) := by
  intro e he
  obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
  obtain ⟨a, ha, hp, hc, hk⟩ := mem_typedAtoms he1
  obtain ⟨hKa, hpca⟩ := hwfO a ha
  have hcW : a.child < Splice.blockWidth x y (b + 1) := hc ▸ e1.child.isLt
  have hW : Splice.width (Splice.blockCut hRoot b) = Splice.blockWidth x y (b + 1) :=
    Splice.width_blockCut hRoot b
  have hmul : (b + 1) * (x - y) = b * (x - y) + (x - y) := Nat.succ_mul b (x - y)
  have hBW : Splice.blockWidth x y (b + 1) = x + b * (x - y) + (x - y) := by
    rw [bw_eq, hmul]; omega
  -- the fields of `e`
  have hepar : (Splice.mapAtom (Fin.cast hW.symm) (Splice.fin_cast_strictMono hW.symm) e1).parent.val
      = a.parent := by
    change (Fin.cast hW.symm e1.parent).val = _; simp [hp]
  have hechild : (Splice.mapAtom (Fin.cast hW.symm) (Splice.fin_cast_strictMono hW.symm) e1).child.val
      = a.child := by
    change (Fin.cast hW.symm e1.child).val = _; simp [hc]
  have hekey : (Splice.mapAtom (Fin.cast hW.symm) (Splice.fin_cast_strictMono hW.symm) e1).key =
      tmpl (D + 1) (Splice.width (Splice.blockCut hRoot b)) a.key := by
    change Keys.relabel e1.key (Fin.cast hW.symm) = _
    rw [hk]
    exact relabel_tmpl_id (hKa.mono (by omega)) _ (fun _ => rfl)
  have hKaW : Below (Splice.width (Splice.blockCut hRoot b)) a.key := hKa.mono (by rw [hW]; omega)
  by_cases hlow : a.child < Splice.blockWidth x y b
  · -- an old atom: it is in the previous graph
    left
    refine ⟨⟨tmpl (D + 1) (Splice.blockWidth x y b) a.key, ⟨a.parent, by omega⟩,
      ⟨a.child, hlow⟩, hpca⟩, typedAtom_mem ha ⟨hpca, hlow⟩, ?_⟩
    apply atom_ext
    · rw [hekey]
      change _ = Keys.relabel (tmpl (D + 1) (Splice.blockWidth x y b) a.key) (Splice.old (Splice.blockCut hRoot b))
      exact (relabel_tmpl_id (hKa.mono (by omega)) (Splice.old (Splice.blockCut hRoot b))
        (fun _ => rfl)).symm
    · exact Fin.ext (by rw [hepar]; rfl)
    · exact Fin.ext (by rw [hechild]; rfl)
  · have hge : Splice.blockWidth x y b ≤ a.child := Nat.le_of_not_lt hlow
    have hge' : x + b * (x - y) ≤ a.child := by rw [bw_eq] at hge; exact hge
    have hxle : x ≤ a.child := le_trans (by rw [bw_eq]; omega) hge
    have hdiv : (a.child - x) / (x - y) = b := by
      apply Nat.div_eq_of_lt_le
      · rw [bw_eq] at hge; omega
      · rw [hBW] at hcW; rw [hmul]; omega
    have hc' := hcls a ha
    simp only [show ¬ a.child < x by omega, if_false, hdiv, Bool.or_eq_true] at hc'
    rcases hc' with hres | hseam
    · -- a reserve atom
      right; left
      obtain ⟨pp, hpp, c, hcE, hcx, hcp, hcc, hck⟩ := reserveOK_spec hres
      obtain ⟨hpc, _, hKc⟩ := wellFormed_spec (hwfS c hcE)
      let c0 : Splice.Atom (Label := X) (D + 1) x :=
        ⟨tmpl (D + 1) x c.key, ⟨c.parent, by omega⟩, ⟨c.child, hcx⟩, hpc⟩
      refine ⟨Splice.mapAtom (Splice.blockSource hRoot b) (Splice.blockSource_strictMono hRoot b) c0,
        List.mem_map.mpr ⟨c0, typedAtom_mem hcE ⟨hpc, hcx⟩, rfl⟩, ?_, ?_, ?_⟩
      · apply Fin.ext
        change _ = (Splice.moved (Splice.blockCut hRoot b) (Splice.blockSource hRoot b ⟨c.parent, by omega⟩)).val
        rw [hepar, moved_source_val, hmul]
        rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · rw [mapColumn_below (show c.parent < y by omega)]; omega
        · rw [mapColumn_above (show ¬ c.parent < y by omega)]; omega
      · apply Fin.ext
        change _ = (Splice.moved (Splice.blockCut hRoot b) (Splice.blockSource hRoot b ⟨c.child, hcx⟩)).val
        rw [hechild, moved_source_val, hmul, mapColumn_above (show ¬ c.child < y by omega)]
        omega
      · rw [hekey]
        change Keys.templateKey (tmpl (D + 1) (Splice.width (Splice.blockCut hRoot b)) a.key) ≤ Keys.templateKey
          (Keys.relabel (Keys.relabel (tmpl (D + 1) x c.key) (Splice.blockSource hRoot b))
            (Splice.moved (Splice.blockCut hRoot b)))
        rw [Splice.relabel_comp]
        rw [relabel_tmpl (hKc.mono (by omega)) (mapColumn y ((b + 1) * (x - y)))
          (Splice.moved (Splice.blockCut hRoot b) ∘ Splice.blockSource hRoot b)
          (fun i => moved_source_val hRoot b i)]
        apply templateKey_le_of_keyLe hKaW
        · rw [← mapKey_eq]
          apply below_mapKey (hKc.mono (show c.parent + 1 ≤ x by omega))
          intro v hv
          apply mapColumn_lt
          rw [hW, hBW, hmul]
          omega
        · exact hck
    · -- a seam atom
      right; right
      obtain ⟨hcB, hlt, _⟩ := seamOK_spec hseam
      have hpB : a.parent < Splice.blockWidth x y b := by rw [bw_eq]; omega
      refine ⟨⟨tmpl (D + 1) (Splice.blockWidth x y b) a.key, ⟨a.parent, hpB⟩⟩, ?_, ?_, ?_, ?_⟩
      · simp only [resN, List.mem_filterMap]
        refine ⟨a, ha, ?_⟩
        have hcond : (a.child == Splice.blockWidth x y b &&
            seamOK D y (x - y) x b Es Kc a) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨by rw [bw_eq]; exact hcB, hseam⟩
        simp [hcond, typedTop, hpB]
      · exact Fin.ext (by rw [hepar]; rfl)
      · apply Fin.ext
        rw [hechild]
        change a.child = Splice.blockWidth x y b
        rw [bw_eq]; exact hcB
      · rw [hekey]
        apply le_of_eq
        change _ = Keys.templateKey
          (Keys.relabel (tmpl (D + 1) (Splice.blockWidth x y b) a.key) (Splice.old (Splice.blockCut hRoot b)))
        rw [relabel_tmpl_id (hKa.mono (by rw [bw_eq]; omega))
          (Splice.old (Splice.blockCut hRoot b)) (fun _ => rfl)]

/-! ## New keys fit their parents -/

theorem tfit_of_raw {m n : Nat} {a : RawAtom} (hS : Sorted a.key) (hB : Below (a.parent + 1) a.key)
    {t : Keys.Template m n} {p : Fin n} (hk : t = tmpl m n a.key) (hp : p.val = a.parent) :
    TFit t p := by
  subst hk
  obtain ⟨pv, hpv⟩ := p
  simp only at hp
  subst hp
  exact tfit_tmpl hS hB hpv

theorem resG_fit {D x y : Nat} {EO : List RawAtom} (hsO : ∀ a ∈ EO, Sorted a.key)
    (hwfO : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child) (b : Nat) :
    ∀ e ∈ resG (X := X) D x y EO b, TFit e.key e.parent := by
  intro e he
  obtain ⟨a, ha, hp, _, hk⟩ := mem_typedAtoms he
  exact tfit_of_raw (hsO a ha) (hwfO a ha).1 hk hp

theorem resN_fit {D x y : Nat} {Es EO : List RawAtom} {Kc : RawKey}
    (hsO : ∀ a ∈ EO, Sorted a.key)
    (hwfO : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child) (b : Nat) :
    ∀ d ∈ resN (X := X) D x y Es EO Kc b, TFit d.key d.parent := by
  intro d hd
  obtain ⟨a, ha, _, hp, hk⟩ := mem_typedTops hd
  exact tfit_of_raw (hsO a ha) (hwfO a ha).1 hk hp

/-! ## Descent through the iterated splice -/

theorem descent_splice {D : Nat} {W : Bands (D + 1) 1 X} {s t : List Nat} {n : Nat} {M MO : Mountain}
    (hM : Canonical.build s = .ok M) (hMO : Canonical.build t = .ok MO) (ρ : Root)
    (hcr : ρ.cr < ρ.x0) (hx : ρ.x0 + 1 = s.length)
    (hlen : t.length = ρ.x0 + n * (ρ.x0 - ρ.cr))
    (hctl : ∃ a ∈ atoms M D, a.parent = ρ.cr ∧ a.child = ρ.x0 ∧ a.key = ρ.control)
    (hwfS : ∀ a ∈ atoms M D, wellFormed D M.size a = true)
    (hwfO : ∀ a ∈ atoms MO D, wellFormed D MO.size a = true)
    (hcls : Classified D ρ.x0 ρ.cr (atoms M D) (atoms MO D) ρ.control)
    (old : Rep W s) :
    ∃ new : Rep W t, ∀ i, new.f i < old.f ⟨s.length - 1, by omega⟩ := by
  obtain ⟨x, y, Kc⟩ := ρ
  simp only at hcr hx hlen hctl hcls
  have hsM : M.size = s.length := Canonical.build_size hM
  have hsO : MO.size = t.length := Canonical.build_size hMO
  set Es := atoms M D with hEs
  set EO := atoms MO D with hEO
  let f : Fin (x + 1) → X := fun i => old.f ⟨i.val, by omega⟩
  have hI : InputFacts W x Es f := by
    refine ⟨fun i j hij => old.mono (show i.val < j.val from hij), ?_, ?_⟩
    · intro a ha; have := hwfS a ha; rwa [hsM, ← hx] at this
    · intro a ha h
      obtain ⟨_, _, hKa⟩ := wellFormed_spec (hwfS a ha)
      have hold := old.holds_raw hM ha ⟨h.1, by omega⟩
      have heval : Keys.eval (tmpl (D + 1) (x + 1) a.key) f =
          Keys.eval (tmpl (D + 1) s.length a.key) old.f :=
        eval_tmpl_width (hKa.mono (by omega)) f old.f (by omega) (fun _ => rfl)
      rw [heval]
      exact hold
  have hwfO' : ∀ a ∈ EO, Below (a.parent + 1) a.key ∧ a.parent < a.child := by
    intro a ha
    obtain ⟨hpc, _, hK⟩ := wellFormed_spec (hwfO a ha)
    exact ⟨hK, hpc⟩
  have hsO : ∀ a ∈ EO, Sorted a.key := atoms_sorted MO D
  have hKc : Below x Kc := by
    obtain ⟨a, ha, hay, _, hak⟩ := hctl
    obtain ⟨_, _, hK⟩ := wellFormed_spec (hwfS a ha)
    rw [← hak]; exact hK.mono (by omega)
  obtain ⟨fn, hstate, _⟩ := iterated_reservoirs hcr (resG D x y EO) (resF D x Es)
    (resT D x Es) (resControl D x y hcr Kc) (resN D x y Es EO Kc) (zeroLabels y f)
    (f ⟨x, by omega⟩) rfl
    (initial_state hcr hI hctl (fun a ha _ => (hwfO' a ha).1) hsO hcls)
    (fun b => block_covered hcr hI.wf hwfO' b)
    (fun b d hd => block_keys hcr hKc hwfO' b d hd)
    (fun b d hd => resN_fit hsO hwfO' b d hd) (fun b e he => resG_fit hsO hwfO' (b + 1) e he)
    (fun b => block_class hcr hI.wf hwfO' hcls b) n
  have hlenW : t.length = Splice.blockWidth x y n := by rw [bw_eq]; exact hlen
  let g : Fin t.length → X := fun i => fn ⟨i.val, by omega⟩
  have hβ : f ⟨x, by omega⟩ = old.f ⟨s.length - 1, by omega⟩ := by
    change old.f _ = old.f _; congr 1; exact Fin.ext (by simp; omega)
  refine ⟨⟨g, fun i j hij => hstate.strict (show i.val < j.val from hij),
    ?_⟩, fun i => ?_⟩
  · intro e he
    have heO : e ∈ typedAtoms (D + 1) t.length EO := by simpa [atomsOf, hMO] using he
    obtain ⟨a, ha, hp, hc, hk⟩ := mem_typedAtoms heO
    obtain ⟨hpa, _, hKa⟩ := wellFormed_spec (hwfO a ha)
    have hcW : a.child < Splice.blockWidth x y n := by rw [← hlenW, ← hc]; exact e.child.isLt
    have hG := hstate.graph _ (typedAtom_mem (m := D + 1) ha ⟨hpa, hcW⟩)
    have heval : Keys.eval (tmpl (D + 1) t.length a.key) g =
        Keys.eval (tmpl (D + 1) (Splice.blockWidth x y n) a.key) fn :=
      eval_tmpl_width (hKa.mono (by omega)) g fn (by omega) (fun _ => rfl)
    change W.R 0 (Keys.eval e.key g) (g e.parent) (g e.child)
    rw [hk, heval]
    have hpe : g e.parent = fn ⟨a.parent, by omega⟩ := by
      change fn _ = _; congr 1; exact Fin.ext (by simp [hp])
    have hce : g e.child = fn ⟨a.child, hcW⟩ := by
      change fn _ = _; congr 1; exact Fin.ext (by simp [hc])
    rw [hpe, hce]
    exact hG
  · rw [← hβ]
    exact hstate.bounded _

/-! ## Descent for one expansion -/

/-- One expansion: a representation of `s` gives a representation of `s[n]` whose
labels are below the last label of `s`, provided the classification holds. -/
theorem descent {D : Nat} {W : Bands (D + 1) 1 X} {s t : List Nat} {n : Nat} (hs : s ≠ [])
    (hrun : Official.expand s n = .ok t) (hcls : classifiedB s n D = true) (old : Rep W s) :
    ∃ new : Rep W t, ∀ i, new.f i <
      old.f ⟨s.length - 1, by have := List.length_pos_iff.mpr hs; omega⟩ := by
  obtain ⟨M, hM⟩ := build_of_expand hrun
  obtain ⟨MO, hMO, _, hcase⟩ := classified_spec hM hrun hcls
  have hV := Canonical.build_valid_of_success hM
  have hwS := atoms_wellFormed hV D
  have hwO := atoms_wellFormed (Canonical.build_valid_of_success hMO) D
  rcases hcase with ⟨hlen, hbase⟩ | ⟨ρ, hroot, hlen, hcl⟩
  · exact descent_delete hM hMO hlen hwS hwO hbase old
  · obtain ⟨hx, hcr, hctl⟩ := root?_spec hV hroot
    rw [Canonical.build_size hM] at hx
    exact descent_splice hM hMO ρ hcr hx hlen hctl hwS hwO hcl old


end WyPto.Band.Descent

#print axioms WyPto.Band.Descent.descent
