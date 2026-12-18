import WyPto.Transfer.Routes

/-!
# A sufficient condition using root columns and counts alone

In each of the two root configurations of notes 18 and 19, the two
routes already move each parent to the same column. It suffices to
show that they produce the same number of cells through each prefix.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp
open OmegaY.Expansion.Dynamics (Expr Lex next)

variable {cr w y q : Nat} {a u : Expr}

/-- The alternatives of notes 18 and 19, with a numerical equality
at each source cut. Equality of cuts is a sufficient condition. -/
def CutsAt (b : LinkedFrames cr w a u) (ha : y < a.val.length)
    (hu : y+w < u.val.length) (q : Nat) : Prop :=
  ∀ (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))
    (c c' : Column) (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c'),
    (cr ≤ t.root.column ∧ t'.root.column = t.root.column + w ∧
      SameCuts b d d' (gapCount b.p.initial b.p'.initial b.p.root w d.j b.refs)) ∨
    (t.root.column ≤ cr ∧ t'.root.column = t.root.column ∧
      ∀ g, FixedLeg t b.p.initial d'.j d'.src g → SameCuts b d d' g)

theorem CutsAt.commute {b : LinkedFrames cr w a u} {ha : y < a.val.length}
    {hu : y+w < u.val.length} (hc : CutsAt b ha hu q) (hcy : cr < y)
    (hyq : y < q) (hq : q < a.val.length) {m : Nat} (hm : 0 < m)
    (hs : a.val.take q = (next (bumpAt a y (by omega) ha) m).val.take q) :
    CommuteAt b ha hu q := by
  intro t t' c c' d d'
  have hf : (a.val.take y).length = y := by rw [List.length_take, min_eq_left ha.le]
  have hf' : (u.val.take (y+w)).length = (a.val.take y).length + w := by
    rw [hf, List.length_take, min_eq_left hu.le]
  rcases hc t t' c c' d d' with ⟨hr, hr', hcount⟩ | ⟨hr, hr', hcount⟩
  · exact (via_shifted b d d' hf' hq (by omega) hr hr').compare hcount
  · have hA : build a.val = .ok b.p.initial := by rw [b.ha, b.p.initial_build]
    obtain ⟨g, hg, hv⟩ := via_fixed b d d' hf' hq (by omega) hr hr'
      (earlierCopies_bump t hA hm hq hs)
    exact hv.compare (hcount g hg)

/-- A local condition tested only at the first differing column. -/
abbrev FrameCondition := ∀ {cr w : Nat} {a u : Expr} {y : Nat},
  LinkedFrames cr w a u → y < a.val.length → y+w < u.val.length → Nat → Prop

def FrameCheck (test : FrameCondition) (b : LinkedFrames cr w a u) (y : Nat) : Prop :=
  ∀ (hy : 1 ≤ y) (ha : y < a.val.length) (hu : y+w < u.val.length),
    let m := a.val.length - y
    let e := next (bumpAt a y hy ha) m
    let e' := next (bumpAt u (y+w) (by omega) hu) m
    ¬ Lex e a → ¬ (u.val <+: e'.val) →
    ∀ q, y < q → q < a.val.length →
      a.val.take q = e.val.take q → u.val.take (q+w) = e'.val.take (q+w) →
      (a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]?) → test b ha hu q

def FrameCuts (b : LinkedFrames cr w a u) (y : Nat) : Prop :=
  FrameCheck (fun b ha hu q => CutsAt b ha hu q) b y

theorem FrameCuts.expanded {b : LinkedFrames cr w a u}
    (h : FrameCuts b y) (hcy : cr < y) : ExpandedParents b y := by
  rw [expandedParents_iff_commute]
  intro hy ha hu m e e' hle hnp q hyq hq hs ht hd
  exact (h hy ha hu hle hnp q hyq hq hs ht hd).commute hcy hyq hq
    (m := m) (by unfold m; omega) hs

def HypFrameCheck (test : FrameCondition) : Prop :=
  ∀ (z : Expr), Dynamics.Generated z → WyPto.Dyn.Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p : Preparation front last),
      let w := front.length - p.root.column
      ∀ k y, front.length + k*w < y+w → y < front.length + k*w →
        ∀ b : LinkedFrames (front.length + k*w - w) w
          (Wseq z front.length w k) (Wseq z front.length w (k+1)), FrameCheck test b y

def HypFrameCuts : Prop := HypFrameCheck (fun b ha hu q => CutsAt b ha hu q)

theorem hypExpandedParents_of_cuts (h : HypFrameCuts) : HypExpandedParents := by
  intro z hzg hzo hzu f l hz hl p w k y hlo hhi b
  have := p.root_before_last
  exact FrameCuts.expanded (h z hzg hzo hzu f l hz hl p k y hlo hhi b) (by dsimp [w] at *; omega)

theorem hypTRw_of_cuts (h : HypFrameCuts) : HypTRw :=
  hypTRw_of_expanded (hypExpandedParents_of_cuts h)

theorem official_of_weak_of_cells_cuts (hc : HypRmkCells) (h : HypFrameCuts)
    {u : Expr} (hu : Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak_of_cells_expanded hc (hypExpandedParents_of_cuts h) hu

theorem omegaType_eq_weak_of_cells_cuts (hc : HypRmkCells) (h : HypFrameCuts) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_expanded hc (hypExpandedParents_of_cuts h)

end WyPto.Chain

#print axioms WyPto.Chain.hypTRw_of_cuts
#print axioms WyPto.Chain.official_of_weak_of_cells_cuts
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_cuts
