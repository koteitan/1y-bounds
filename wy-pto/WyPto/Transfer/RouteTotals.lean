import WyPto.Transfer.ParentTotals
import WyPto.Transfer.RouteRuns

/-!
# Exact reduction to the number of insertions per final parent

The two stages of each route contribute additively. The original
cells cancel, including the phantom.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp ParentScan
open OmegaY.Expansion.Dynamics (Expr)

variable {f f' : List Nat} {l l' cr w q : Nat} {a u : Expr}
  {t : Preparation f l} {t' : Preparation f' l'} {c c' : Column}
  {b : LinkedFrames cr w a u}

def BalancedAt (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (g : List Endpoint → Nat) (k : Nat) : Prop :=
  let source := d.src.toList.map RL
  let outer := shiftParent b.p.root.column w
  let inner := shiftParent t.root.column d.shift
  let direct := shiftParent t'.root.column d'.shift
  insertedCount (outer ∘ inner) g k source +
    insertedCount direct (gapCount b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs)
      k (d'.src.toList.map RL) =
    insertedCount (outer ∘ inner) (gapCount b.p.initial b.p.initial t.root d.shift d.j d.refs)
      k source +
      insertedCount outer (gapCount b.p.initial b.p'.initial b.p.root w q b.refs)
        k (c.toList.map RL)

/-- Only parents of the common source at or beyond the nearer root can matter. -/
def SameInsertions (b : LinkedFrames cr w a u)
    (d : LocalCopy t b.p.initial q c) (d' : LocalCopy t' b.p'.initial (q+w) c')
    (g : List Endpoint → Nat) : Prop :=
  ∀ p, p + 1 ∈ parents d.src → min cr t.root.column ≤ p →
    BalancedAt b d d' g (shiftParent b.p.root.column w (shiftParent t.root.column d.shift p) + 1)

private theorem support {lo k : Nat} {g : List Endpoint → Nat} {φ : Nat → Nat}
    (hg : GapFrom lo g) (hφ : StrictMono φ) {xs : List Endpoint}
    (hne : insertedCount φ g k xs ≠ 0) :
    k ∈ xs.map (parentNumber φ) ∧ lo < k := by
  suffices ∀ (pre ys : List Endpoint), insertedCount φ (fun zs => g (pre ++ zs)) k ys ≠ 0 →
      k ∈ ys.map (parentNumber φ) ∧ lo < k by
    exact this [] xs hne
  intro pre ys
  induction ys generalizing pre with
  | nil => simp [insertedCount]
  | cons x ys ih =>
    intro hn
    rw [insertedCount] at hn
    by_cases ht : insertedCount φ (fun zs => g ((pre ++ [x]) ++ zs)) k ys = 0
    · simp only [List.append_assoc, List.cons_append, List.nil_append] at ht
      rw [ht, Nat.add_zero] at hn
      split at hn
      · rename_i he
        obtain ⟨p, hp, hle⟩ := hg pre x hn
        refine ⟨List.mem_cons.mpr (.inl he.symm), ?_⟩
        rw [← he, parentNumber, hp]
        exact Nat.lt_succ_of_le (hle.trans (hφ.id_le _))
      · contradiction
    · obtain ⟨hm, hl⟩ := ih _ ht
      exact ⟨List.mem_cons.mpr (.inr hm), hl⟩

private theorem Via.balance {d : LocalCopy t b.p.initial q c}
    {d' : LocalCopy t' b.p'.initial (q+w) c'} {φ : Nat → Nat} {g : List Endpoint → Nat}
    (v : Via b d d' φ g) (h : SameInsertions b d d' g) (k : Nat) :
    BalancedAt b d d' g k := by
  let outer := shiftParent b.p.root.column w
  let inner := shiftParent t.root.column d.shift
  let direct := shiftParent t'.root.column d'.shift
  let src := d.src.toList.map RL
  let lo := min cr t.root.column
  by_cases hk : k ∈ src.map (parentNumber (outer ∘ inner)) ∧ lo < k
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp hk.1
    have hl := hk.2
    cases hp : x.2 with
    | none => simp [parentNumber, hp] at he; omega
    | some p =>
      simp only [parentNumber, hp, Function.comp_apply] at he
      rw [← he]
      apply h p.column
      · exact List.mem_map.mpr ⟨x, hx, by simp [parentNumber, hp]⟩
      · by_contra! hlt
        simp only [outer, inner, shiftParent, b.root, lo] at he hl
        split_ifs at he <;> omega
  have hzero {ψ : Nat → Nat} {xs : List Endpoint} {f : List Endpoint → Nat}
      (hψ : StrictMono ψ) (hf : GapFrom lo f)
      (hm : k ∈ xs.map (parentNumber ψ) → k ∈ src.map (parentNumber (outer ∘ inner))) :
      insertedCount ψ f k xs = 0 := by
    by_contra hn
    obtain ⟨hmem, hle⟩ := support hf hψ hn
    exact hk ⟨hm hmem, hle⟩
  have ho : StrictMono outer := shiftParent_strict _ _
  have hi : StrictMono inner := shiftParent_strict _ _
  have hd : StrictMono direct := shiftParent_strict _ _
  unfold BalancedAt
  dsimp only
  rw [hzero (ho.comp hi) v.first id,
    hzero hd (gap_from v.second _ _ _ _ _) (by
      rw [second_labels v.codes direct, show direct ∘ φ = outer ∘ inner from v.shifts]
      exact fun hm => mem_repeat hm),
    hzero (ho.comp hi) (gap_from (min_le_right _ _) _ _ _ _ _) id,
    hzero ho (gap_from (show lo ≤ b.p.root.column by rw [b.root]; exact min_le_left _ _) _ _ _ _ _)
      (by rw [second_labels d.codes outer]; exact fun hm => mem_repeat hm)]

theorem Via.compare_iff_insertions {d : LocalCopy t b.p.initial q c}
    {d' : LocalCopy t' b.p'.initial (q+w) c'} {φ : Nat → Nat} {g : List Endpoint → Nat}
    (v : Via b d d' φ g) :
    copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c ↔ SameInsertions b d d' g := by
  have he : copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c ↔ ∀ k, BalancedAt b d d' g k :=
    compose_eq_iff_inserted b.p.initial_valid (build_normal_of_success b.p.initial_build)
      ((Nat.zero_le _).trans_lt d.right) d.source v.codes d.codes v.shifts
      ((shiftParent_strict _ _).comp (shiftParent_strict _ _))
  exact he.trans ⟨fun h _ _ _ => h _, v.balance⟩

abbrev RouteTotals : FrameCondition := fun b ha hu q =>
  RouteTest (fun b d d' g => SameInsertions b d d' g) b ha hu q

def HypRouteTotals : Prop := HypFrameCheck (fun b ha hu q => RouteTotals b ha hu q)

theorem hypExpandedParents_iff_totals : HypExpandedParents ↔ HypRouteTotals :=
  hypExpandedParents_iff_test (test := fun b d d' g => SameInsertions b d d' g)
    (fun v => v.compare_iff_insertions)

theorem official_of_weak_of_cells_totals (hc : HypRmkCells) (hn : HypRouteTotals)
    {u : Expr} (hu : Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak_of_cells_expanded hc (hypExpandedParents_iff_totals.mpr hn) hu

theorem omegaType_eq_weak_of_cells_totals (hc : HypRmkCells) (hn : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_expanded hc (hypExpandedParents_iff_totals.mpr hn)

end WyPto.Chain

#print axioms WyPto.Chain.hypExpandedParents_iff_totals
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_totals
