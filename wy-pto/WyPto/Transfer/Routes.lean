import WyPto.Transfer.Commute
import WyPto.Transfer.Cuts

/-!
# Parent shifts along the two routes in cases (A) and (B)

In case (A) the source of the direct copy is a frame copy. In case
(B) it is either the same source, or an earlier copy by the first
bumped prefix. These facts concern the actual columns, not just positions.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp ParentScan
open OmegaY.Expansion.Dynamics (Expr next)

variable {f f' : List Nat} {l l' cr w y q : Nat} {a u : Expr}
  {t : Preparation f l} {t' : Preparation f' l'} {c c' : Column}
  {b : LinkedFrames cr w a u}

/-- A nonempty gap needs a parent at or to the right of the root. -/
def GapFrom (lo : Nat) (g : List Endpoint → Nat) : Prop :=
  ∀ (xs : List Endpoint) (x : Endpoint), g (xs ++ [x]) ≠ 0 →
    ∃ p, x.2 = some p ∧ lo ≤ p.column

theorem gap_from {lo : Nat} {r : Ref} (h : lo ≤ r.column)
    (A U : Mountain) (w j : Nat) (refs : List Ref) : GapFrom lo (gapCount A U r w j refs) := by
  rintro xs ⟨row, _ | p⟩ hg
  · simp [gapCount] at hg
  refine ⟨p, rfl, ?_⟩
  simp only [gapCount, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at hg
  cases he : xs.reverse with
  | nil => simp_all
  | cons x tail =>
    rw [he] at hg
    by_cases hm : markerVia A r j x.1 p = true
    · exact h.trans (markerVia_root_le hm)
    · simp [hm] at hg

/-- A source for the second route with the correct composite shift. -/
structure Via (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (φ : Nat → Nat) (g : List Endpoint → Nat) : Prop where
  codes : parents d'.src = repeatParents φ g (d.src.toList.map RL)
  shifts : shiftParent t'.root.column d'.shift ∘ φ =
      shiftParent b.p.root.column w ∘ shiftParent t.root.column d.shift
  first : GapFrom (min cr t.root.column) g
  second : min cr t.root.column ≤ t'.root.column

/-- Number of output cells through the first i cells of the common source. -/
def SameCuts (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (g : List Endpoint → Nat) : Prop :=
  ∀ i, i ≤ d.src.size →
    cut (gapCount b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs)
        (d'.src.toList.map RL) (cut g (d.src.toList.map RL) i) =
    cut (gapCount b.p.initial b.p'.initial b.p.root w q b.refs)
        (c.toList.map RL)
        (cut (gapCount b.p.initial b.p.initial t.root d.shift d.j d.refs) (d.src.toList.map RL) i)

theorem Via.compare {d : LocalCopy t b.p.initial q c}
    {d' : LocalCopy t' b.p'.initial (q+w) c'} {φ : Nat → Nat} {g : List Endpoint → Nat}
    (v : Via b d d' φ g) (hc : SameCuts b d d' g) :
    copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c := by
  apply compose_eq v.codes d.codes v.shifts
  intro i hi
  exact hc i (by simpa using hi)

/-- Case (A). The two inner copies have the same displacement. The new
source is the frame image of the old source. -/
theorem via_shifted (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (hf : f'.length = f.length + w) (hq : q < a.val.length) (hy : f.length < q)
    (hr : cr ≤ t.root.column) (hr' : t'.root.column = t.root.column + w) :
    Via b d d' (shiftParent cr w)
      (gapCount b.p.initial b.p'.initial b.p.root w d.j b.refs) := by
  have h1 := d'.right
  have h2 := d'.upper
  have h3 := d.dest
  have h4 := d'.dest
  have hs : d.shift = d'.shift := by
    apply align_shifts (j' := d'.j - w) d.right d.upper (by omega) (by omega) (by omega) d.block
    rw [← show f'.length - t'.root.column = f.length - t.root.column by omega]
    exact d'.block
  have hj : d'.j = d.j+w := by omega
  have hA : build a.val = .ok b.p.initial := by rw [b.ha, b.p.initial_build]
  have hU : build u.val = .ok b.p'.initial := by rw [b.hu, b.p'.initial_build]
  refine ⟨?_, ?_, gap_from (by rw [b.root]; omega) _ _ _ _ _, by omega⟩
  · have hd := b.parents_eq (hr.trans_lt d.right) (d.upper.trans_lt (hy.trans hq)) hA hU
      d.source (show b.p'.initial[d.j+w]? = some d'.src by rw [← hj]; exact d'.source)
    unfold copiedParents at hd
    rw [b.root] at hd
    exact hd
  · rw [b.root]
    funext k
    simp only [Function.comp_apply, shiftParent]
    split_ifs <;> omega

/-- Before the first difference all earlier columns past y are actual
local copies in A. -/
def EarlierCopies (t : Preparation f l) (A : Mountain) (q : Nat) : Prop :=
  ∀ k, f.length < k → k < q → ∃ v, A[k]? = some v ∧ Nonempty (LocalCopy t A k v)

theorem earlierCopies_bump {hy : 1 ≤ y} {ha : y < a.val.length} {m : Nat}
    (t : Preparation (a.val.take y) (a.val[y]+1)) {A : Mountain} (hA : build a.val = .ok A)
    (hm : 0 < m) (hq : q < a.val.length)
    (hs : a.val.take q = (next (bumpAt a y hy ha) m).val.take q) : EarlierCopies t A q := by
  intro k hk hkq
  obtain ⟨E, he, _⟩ := build_total (next (bumpAt a y hy ha) m).property
  have hpre := prefix_columns hA he hq hs
  have hpos := OmegaY.Official.Reconstruction.legal_pos a.property _ (List.getElem_mem ha)
  have hv : k < A.size := by rw [build_size hA]; omega
  have hc := Array.getElem?_eq_getElem hv
  exact ⟨_, hc, localCopy_of_next (v := bumpAt a y hy ha) rfl (by omega) t hm hk he
    (fun i hi => hpre i (hi.trans hkq)) ((hpre k hkq).symm.trans hc)⟩

/-- The first leg in case (B) is empty when the source is at or before
the bump. Otherwise it uses the earlier copy ending at that source. -/
def FixedLeg (t : Preparation f l) (A : Mountain) (k : Nat) (v : Column)
    (g : List Endpoint → Nat) : Prop :=
  (k ≤ f.length ∧ g = fun _ => 0) ∨
    (f.length < k ∧ ∃ e : LocalCopy t A k v,
      g = gapCount A A t.root e.shift e.j e.refs)

private theorem repeat_zero (xs : List Endpoint) :
    repeatParents id (fun _ => 0) xs = xs.map (parentNumber id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [repeatParents, ih]

private theorem fixed_source {A : Mountain} {v : Column} (d : LocalCopy t A q c)
    (earlier : EarlierCopies t A q) {k : Nat} (hk : k < q) (hv : A[k]? = some v)
    (he : k + (f.length - t.root.column) = q) :
    ∃ g, FixedLeg t A k v g ∧ parents v =
      repeatParents (shiftParent t.root.column (d.shift - (f.length - t.root.column)))
        g (d.src.toList.map RL) := by
  have h1 := d.right
  have h2 := d.upper
  have hd := d.dest
  obtain ⟨i, hi, hi'⟩ := d.block
  cases i with
  | zero => omega
  | succ i =>
    rw [Nat.succ_mul] at hi'
    have hki : d.j + i*(f.length - t.root.column) = k := by omega
    by_cases hz : i = 0
    · subst i
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hki hi'
      have hv' : v = d.src := Option.some.inj (hv.symm.trans (hki ▸ d.source))
      refine ⟨fun _ => 0, Or.inl ⟨by omega, rfl⟩, ?_⟩
      rw [hi', Nat.sub_self, show shiftParent t.root.column 0 = id from by
        funext x; simp [shiftParent], repeat_zero, hv']
      rfl
    · have hh := Nat.le_mul_of_pos_left (f.length - t.root.column) (Nat.pos_of_ne_zero hz)
      have hkt : f.length < k := by omega
      obtain ⟨v', hv', ⟨e⟩⟩ := earlier k hkt hk
      obtain rfl := Option.some.inj (hv.symm.trans hv')
      have hs := align_shifts d.right d.upper e.right e.upper (hki.trans e.dest.symm)
        ⟨i, Nat.pos_of_ne_zero hz, rfl⟩ e.block
      have hj : e.j = d.j := by have := e.dest; omega
      have hv'' : e.src = d.src := Option.some.inj (e.source.symm.trans (by rw [hj]; exact d.source))
      refine ⟨_, Or.inr ⟨hkt, e, rfl⟩, ?_⟩
      rw [e.codes, show d.shift - (f.length - t.root.column) = e.shift by omega, ← hv'']
      rfl

/-- Case (B). The U copy is in its first block. At its source column,
A and U still agree, including any earlier copy made by t. -/
theorem via_fixed (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (hf : f'.length = f.length + w) (hq : q < a.val.length) (hy : cr < f.length)
    (hr : t.root.column ≤ cr) (hr' : t'.root.column = t.root.column)
    (earlier : EarlierCopies t b.p.initial q) :
    ∃ g, FixedLeg t b.p.initial d'.j d'.src g ∧
      Via b d d' (shiftParent t.root.column (d.shift - (f.length - t.root.column))) g := by
  have hL : b.f.length = cr+w := by
    have := b.p.root_before_last
    have := b.root
    have := b.width
    omega
  have hbound : q ≤ b.f.length := by rw [b.ha, List.length_append, List.length_singleton] at hq; omega
  have h1 := d'.right
  have h2 := d'.dest
  obtain ⟨i, hi, he⟩ := d'.block
  have hi1 : i = 1 := by
    by_contra hn
    have hmul := Nat.mul_le_mul_right (f'.length - t'.root.column) (show 2 ≤ i by omega)
    rw [Nat.two_mul] at hmul
    omega
  rw [hi1, Nat.one_mul] at he
  have hk : d'.j < q := by omega
  have hv : b.p.initial[d'.j]? = some d'.src := by
    rw [WyPto.Mountain.initial_eq_reduced_of_lt b.p b.hl (by omega),
      ← link_preserves b.link d'.j (by rw [b.p.reduced_size_eq]; omega)]
    exact d'.source
  obtain ⟨g, hg, hp⟩ := fixed_source d earlier hk hv (by omega)
  have hgap : GapFrom (min cr t.root.column) g := by
    rcases hg with ⟨_, rfl⟩ | ⟨_, e, rfl⟩
    · exact fun _ _ h => (h rfl).elim
    · exact gap_from (min_le_right _ _) _ _ _ _ _
  refine ⟨g, hg, hp, ?_, hgap, by omega⟩
  have hw : f.length - t.root.column ≤ d.shift := by
    obtain ⟨j, hj, hshift⟩ := d.block
    rw [hshift]
    exact Nat.le_mul_of_pos_left _ hj
  rw [b.root]
  funext k
  simp only [Function.comp_apply, shiftParent]
  split_ifs <;> omega

end WyPto.Chain

#print axioms WyPto.Chain.via_shifted
#print axioms WyPto.Chain.via_fixed
#print axioms WyPto.Chain.Via.compare
