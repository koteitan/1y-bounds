import WyPto.Transfer.RunCuts
import WyPto.Transfer.RootCases

/-!
# The transfer identity is equivalent to counts at changes of parent

Both routes are determined at the first difference. For the fixed
route, the local execution at its source also determines its gap rule.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp ParentScan
open OmegaY.Expansion.Dynamics (Expr next)

variable {f f' : List Nat} {l l' cr w y q : Nat} {a u : Expr}
  {t : Preparation f l} {t' : Preparation f' l'} {c c' : Column}
  {b : LinkedFrames cr w a u}

def SameRunCuts (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (g : List Endpoint → Nat) : Prop :=
  ∀ i, RunEnd (d.src.toList.map RL) i →
    cut (gapCount b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs)
        (d'.src.toList.map RL) (cut g (d.src.toList.map RL) i) =
    cut (gapCount b.p.initial b.p'.initial b.p.root w q b.refs)
        (c.toList.map RL)
        (cut (gapCount b.p.initial b.p.initial t.root d.shift d.j d.refs) (d.src.toList.map RL) i)

theorem Via.compare_iff {d : LocalCopy t b.p.initial q c}
    {d' : LocalCopy t' b.p'.initial (q+w) c'} {φ : Nat → Nat} {g : List Endpoint → Nat}
    (v : Via b d d' φ g) :
    copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c ↔ SameRunCuts b d d' g :=
  compose_eq_iff_runs v.codes d.codes v.shifts
    ((shiftParent_strict _ _).comp (shiftParent_strict _ _)).injective

theorem FixedLeg.unique {A : Mountain} {g g' : List Endpoint → Nat}
    (hg : FixedLeg t A q c g) (hg' : FixedLeg t A q c g') : g = g' := by
  rcases hg with ⟨hq, rfl⟩ | ⟨hq, d, rfl⟩ <;>
    rcases hg' with ⟨hq', rfl⟩ | ⟨hq', e, rfl⟩
  · rfl
  · omega
  · omega
  have he := align_shifts d.right d.upper e.right e.upper
    (d.dest.trans e.dest.symm) d.block e.block
  have hj : d.j = e.j := by have := d.dest; have := e.dest; omega
  have hm := d.selected
  rw [he, e.selected] at hm
  rw [he, hj, ← Except.ok.inj hm]

def ExactRule (test : RouteRule) : Prop :=
  ∀ {f f' : List Nat} {l l' cr w q : Nat} {a u : Expr}
    {t : Preparation f l} {t' : Preparation f' l'} {c c' : Column}
    {b : LinkedFrames cr w a u} {d : LocalCopy t b.p.initial q c}
    {d' : LocalCopy t' b.p'.initial (q+w) c'} {φ : Nat → Nat} {g : List Endpoint → Nat},
    Via b d d' φ g →
    (copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c ↔ test b d d' g)

variable {test : RouteRule}

theorem commute_iff_test (exactTest : ExactRule test) {ha : y < a.val.length} {hu : y+w < u.val.length}
    (hcy : cr < y) (hyq : y < q) (hq : q < a.val.length) {m : Nat} (hm : 0 < m)
    (hs : a.val.take q = (next (bumpAt a y (by omega) ha) m).val.take q) :
    CommuteAt b ha hu q ↔ RouteTest test b ha hu q := by
  have hf : (a.val.take y).length = y := by rw [List.length_take, min_eq_left ha.le]
  have hf' : (u.val.take (y+w)).length = (a.val.take y).length + w := by
    rw [hf, List.length_take, min_eq_left hu.le]
  have hA : build a.val = .ok b.p.initial := by rw [b.ha, b.p.initial_build]
  constructor
  · intro hc t t' c c' d d'
    constructor
    · intro hr hr'
      exact (exactTest (via_shifted b d d' hf' hq (by omega) hr hr')).mp (hc t t' c c' d d')
    · intro hr hr' g hg
      obtain ⟨g', hg', v⟩ := via_fixed b d d' hf' hq (by omega) hr hr'
        (earlierCopies_bump t hA hm hq hs)
      rw [hg.unique hg']
      exact (exactTest v).mp (hc t t' c c' d d')
  · intro h t t' c c' d d'
    rcases b.root_cases t t' hcy (by omega) with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
    · exact (exactTest (via_shifted b d d' hf' hq (by omega) hr hr')).mpr
        ((h t t' c c' d d').1 hr hr')
    · obtain ⟨g, hg, v⟩ := via_fixed b d d' hf' hq (by omega) hr hr'
        (earlierCopies_bump t hA hm hq hs)
      exact (exactTest v).mpr ((h t t' c c' d d').2 hr hr' g hg)

theorem expandedParents_iff_test (exactTest : ExactRule test) (hcy : cr < y) :
    ExpandedParents b y ↔ FrameCheck (fun b ha hu q => RouteTest test b ha hu q) b y := by
  rw [expandedParents_iff_commute]
  constructor
  · intro h hy ha hu m e e' hle hnp q hyq hq hs ht hd
    exact (commute_iff_test exactTest hcy hyq hq (m := m) (by unfold m; omega) hs).mp
      (h hy ha hu hle hnp q hyq hq hs ht hd)
  · intro h hy ha hu m e e' hle hnp q hyq hq hs ht hd
    exact (commute_iff_test exactTest hcy hyq hq (m := m) (by unfold m; omega) hs).mpr
      (h hy ha hu hle hnp q hyq hq hs ht hd)

theorem hypExpandedParents_iff_test (exactTest : ExactRule test) :
    HypExpandedParents ↔ HypFrameCheck (fun b ha hu q => RouteTest test b ha hu q) := by
  constructor
  · intro h z hzg hzo hzu f l hz hl p w k y hlo hhi b
    exact (expandedParents_iff_test exactTest (b := b) (y := y) (by omega)).mp
      (h z hzg hzo hzu f l hz hl p k y hlo hhi b)
  · intro h z hzg hzo hzu f l hz hl p w k y hlo hhi b
    exact (expandedParents_iff_test exactTest (b := b) (y := y) (by omega)).mpr
      (h z hzg hzo hzu f l hz hl p k y hlo hhi b)

/-- Stop at the end of each maximal run. -/
abbrev RouteRuns : FrameCondition := fun b ha hu q =>
  RouteTest (fun b d d' g => SameRunCuts b d d' g) b ha hu q

def HypRouteRuns : Prop := HypFrameCheck (fun b ha hu q => RouteRuns b ha hu q)

theorem hypExpandedParents_iff_runs : HypExpandedParents ↔ HypRouteRuns :=
  hypExpandedParents_iff_test (test := fun b d d' g => SameRunCuts b d d' g)
    (fun v => v.compare_iff)

theorem official_of_weak_of_cells_runs (hc : HypRmkCells) (hn : HypRouteRuns)
    {u : Expr} (hu : Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak_of_cells_expanded hc (hypExpandedParents_iff_runs.mpr hn) hu

theorem omegaType_eq_weak_of_cells_runs (hc : HypRmkCells) (hn : HypRouteRuns) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_expanded hc (hypExpandedParents_iff_runs.mpr hn)

end WyPto.Chain

#print axioms WyPto.Chain.hypExpandedParents_iff_runs
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_runs
