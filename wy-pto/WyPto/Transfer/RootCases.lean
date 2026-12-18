import WyPto.Transfer.RootLanding

/-!
# The root dichotomy for all interior positions

The two root configurations are exhaustive, independently of the
comparison at the first difference. Only the two numerical count
identities remain in the transfer condition.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry WyPto.Cmp
open OmegaY.Expansion.Dynamics (Expr)

variable {cr w y q : Nat} {a u : Expr} (b : LinkedFrames cr w a u)
    {ha : y < a.val.length} {hu : y+w < u.val.length}
    (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))

include b in
/-- A root to the left stays fixed. In the frame root column it may
also move to the boundary. -/
theorem LinkedFrames.root_at_or_left (hcy : cr < y) (hy : y+1 < a.val.length)
    (hk : t.root.column ≤ cr) :
    t'.root.column = t.root.column ∨ (t.root.column = cr ∧ t'.root.column = cr+w) := by
  obtain ⟨s, v, hs, ht, _, hv, ht', _⟩ := b.bump_ties t t' hy
  let R := b.p.spliceMountain b.hl 2
  have hsize : v.1.val < R.size := v.1.isLt
  have hrun : expandDiagram (b.f ++ [b.l]) 2 = .ok R :=
    b.p.expandDiagram_eq_spliceMountain b.hl (by decide)
  have hr : b.p.root.column < s.1.val := by rw [hs, b.root]; exact hcy
  have hx : s.1.val ≤ b.f.length := by
    simp only [b.ha, List.length_append, List.length_singleton] at hy
    omega
  have hsize' : s.1.val + (b.f.length - b.p.root.column) < R.size := by
    rw [hs, b.width, ← hv]; exact hsize
  have hle := hk.trans_eq b.root.symm
  have hm : ¬ BucketMem b.p.marked s.1.val (Frame.ref s) := fun h =>
    not_lt_of_ge hle (marker_firstTie b.hl (by decide) hrun ht hr hx hsize' h).1
  let P := fun j => j = t.root.column ∨ (t.root.column = cr ∧ j = cr+w)
  suffices h : ∃ z : (Frame.ofMountain R).Node,
      z.1.val = s.1.val + (b.f.length - b.p.root.column) ∧ ∃ j, P j ∧ FirstTie R z j by
    obtain ⟨z, hz, j, hj, htz⟩ := h
    rw [hs, b.width] at hz
    rw [(ht'.unique htz (hv.trans hz.symm)).2]
    exact hj
  apply effective_firstTie_some b.hl (by decide) hrun ht hr hx hsize' hm
  intro u o ex hb he href
  have hreal : Frame.Real ex.source := by rw [he]; exact ht.real
  have hnm : ¬ BucketMem b.p.marked ex.source.1.val (Frame.ref ex.source) := by
    rw [he]; exact hm
  have hit : Lands b.p.reduced ex.source t.root.column := by rw [he]; exact ht.lands
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hit
    rcases lands_root ex b.hl (by decide) hrun hb hreal hnm href hit with hf | hm'
    · exact ⟨_, Or.inl heq.symm, hf⟩
    · have hwidth := b.width
      have hroot := b.p.root_before_last
      have hcr := heq.trans b.root
      exact ⟨_, Or.inr ⟨hcr, by omega⟩, hm'⟩
  · exact ⟨_, Or.inl rfl, lands_left ex b.hl (by decide) hrun hreal hnm href hit hlt⟩

include b in
theorem LinkedFrames.root_fixed (hcy : cr < y) (hy : y+1 < a.val.length)
    (hk : t.root.column < cr) : t'.root.column = t.root.column :=
  (b.root_at_or_left t t' hcy hy hk.le).resolve_right (fun h => hk.ne h.1)

include b in
theorem LinkedFrames.root_cases (hcy : cr < y) (hy : y+1 < a.val.length) :
    (cr ≤ t.root.column ∧ t'.root.column = t.root.column+w) ∨
    (t.root.column ≤ cr ∧ t'.root.column = t.root.column) := by
  rcases lt_or_ge cr t.root.column with h | h
  · exact .inl ⟨h.le, b.root_shifted t t' hcy hy h⟩
  rcases b.root_at_or_left t t' hcy hy h with hf | ⟨he, hm⟩
  · exact .inr ⟨h, hf⟩
  · exact .inl ⟨he.ge, by rw [he, hm]⟩

/-- A count test can be applied with either choice of first leg. -/
abbrev RouteRule := ∀ {f f' : List Nat} {l l' cr w q : Nat} {a u : Expr}
    {t : Preparation f l} {t' : Preparation f' l'} {c c' : Column}
    (b : LinkedFrames cr w a u), LocalCopy t b.p.initial q c →
    LocalCopy t' b.p'.initial (q+w) c' → (List Endpoint → Nat) → Prop

def RouteTest (test : RouteRule) (b : LinkedFrames cr w a u) (ha : y < a.val.length)
    (hu : y+w < u.val.length) (q : Nat) : Prop :=
  ∀ (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))
    (c c' : Column) (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c'),
    (cr ≤ t.root.column → t'.root.column = t.root.column + w →
      test b d d' (gapCount b.p.initial b.p'.initial b.p.root w d.j b.refs)) ∧
    (t.root.column ≤ cr → t'.root.column = t.root.column →
      ∀ g, FixedLeg t b.p.initial d'.j d'.src g → test b d d' g)

/-- Both routes agree on counts through every prefix. -/
abbrev RouteCounts : FrameCondition := fun b ha hu q =>
  RouteTest (fun b d d' g => SameCuts b d d' g) b ha hu q

def HypRouteCounts : Prop := HypFrameCheck (fun b ha hu q => RouteCounts b ha hu q)

theorem hypFrameCuts_of_counts (hc : HypRouteCounts) :
    HypFrameCuts := by
  intro z hzg hzo hzu f l hz hl p w k y hlo hhi b hy ha hu m e e' hle hnp q hyq hq hs ht hd t t' c c' d d'
  have counts : RouteCounts b ha hu q :=
    hc z hzg hzo hzu f l hz hl p k y hlo hhi b hy ha hu hle hnp q hyq hq hs ht hd
  have hcy : f.length + k*w - w < y := by omega
  rcases b.root_cases t t' hcy (by omega) with ⟨h, he⟩ | ⟨h, he⟩
  · exact .inl ⟨h, he, (counts t t' c c' d d').1 h he⟩
  · exact .inr ⟨h, he, (counts t t' c c' d d').2 h he⟩

theorem official_of_weak_of_cells_counts (hc : HypRmkCells)
    (hn : HypRouteCounts)
    {u : Expr} (hu : Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak_of_cells_cuts hc (hypFrameCuts_of_counts hn) hu

theorem omegaType_eq_weak_of_cells_counts (hc : HypRmkCells)
    (hn : HypRouteCounts) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_cuts hc (hypFrameCuts_of_counts hn)

end WyPto.Chain

#print axioms WyPto.Chain.LinkedFrames.root_fixed
#print axioms WyPto.Chain.LinkedFrames.root_cases
#print axioms WyPto.Chain.official_of_weak_of_cells_counts
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_counts
