import WyPto.Transfer.High
import OmegaY.Canonical.RealLegs

/-!
# Removing the entire upper loop from the bucket comparison
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon WyPto.Chain
open OmegaY.Expansion (Preparation)
open OmegaY.Expansion.Dynamics (Expr)

variable {f : List Nat} {l m X j : Nat} {p : Preparation f l} {c b : Column} {ctx : Context}

/-- Run just the initial items with the reduced marker table. -/
def lowerRun (p : Preparation f l) (ctx : Context) :=
  (lowerItems (official p.lastTop.row)).mapM fun z => runItemO (bucketOracles p) ctx z.1 z.2

private def upperStep (τ : Row) (z : Ref × Cell) (es : List Emit) :
    Result (ForInStep (List Emit)) :=
  if τ ≤ official z.2.row then
    Except.bind (leftColumn z.2) fun v =>
      .ok (.yield (es ++ [⟨official z.2.row, some v⟩]))
  else .ok (.yield es)

private theorem loop_lower (O : Oracles) (ctx : Context) (xs : List (Nat × Item))
    (es : List Emit) :
    forIn xs es (fun z acc => Except.bind (runItemO O ctx z.1 z.2)
      (fun v => Except.ok (ForInStep.yield (acc ++ v)))) =
    Except.bind (xs.mapM (fun z => runItemO O ctx z.1 z.2)) (fun vs => .ok (es ++ vs.flatten)) := by
  induction xs generalizing es with
  | nil => simp [pure, Except.pure, Except.bind]
  | cons x xs ih =>
    rw [List.forIn_cons, List.mapM_cons]
    cases h : runItemO O ctx x.1 x.2 with
    | error _ => rfl
    | ok v =>
      refine (ih (es ++ v)).trans ?_
      cases xs.mapM (fun z => runItemO O ctx z.1 z.2) <;>
        simp [bind, Except.bind, pure, Except.pure]

private theorem loop_upper (hl : 1 < l) (hb : p.initial[j]? = some b)
    (ctx : Context) (xs : List (Ref × Cell)) (hxs : ∀ z ∈ xs, z ∈ realNodes p.initial j) :
    let top := p.lastTop.row
    let ys := (xs.map Prod.snd).filter (fun x => decide (top ≤ x.row))
    ∃ us : List Emit,
      (∀ es, forIn xs es (upperStep (official top)) = .ok (es ++ us)) ∧
      us.map (fun e => stored e.row) = ys.map Cell.row ∧
      us.map (emitCode ctx) = codesOf (shiftParent ctx.rootColumn (ctx.width * ctx.block)) ys := by
  dsimp only
  induction xs with
  | nil => exact ⟨[], fun es => by rw [List.append_nil]; rfl, rfl, rfl⟩
  | cons z xs ih =>
    obtain ⟨us, hrun, hrows, hcodes⟩ := ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    have hz := hxs z List.mem_cons_self
    have hz1 := realNodes_row_one_le p.initial_valid hz
    have htop := p.top_row_gt_one hl
    by_cases he : p.lastTop.row ≤ z.2.row
    · have hoff := official_mono htop.le he
      obtain ⟨b', k, hb', hk, _⟩ := mem_realNodes_iff.mp hz
      cases Option.some.inj (hb'.symm.trans hb)
      have hk' : 1 < k+1 := by
        by_contra hh
        rw [show k+1 = 1 by omega] at hk
        rw [(WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid hb).bottom_row _ hk] at he
        exact (not_le.mpr htop) he
      obtain ⟨q,_,hq,_⟩ := build_above_bottom_stored_parent p.initial_build
        ((cellAt_ok_iff (ref := ⟨j,k+1⟩) (cell := z.2)).mpr ⟨_,hb,hk⟩) hk'
      refine ⟨⟨official z.2.row, some q.column⟩ :: us, ?_, ?_, ?_⟩
      · intro es
        rw [List.forIn_cons]
        simp only [upperStep, if_pos hoff, leftColumn_of hq, bind, Except.bind]
        refine (hrun (es ++ [⟨official z.2.row, some q.column⟩])).trans ?_
        rw [List.append_assoc]; rfl
      · simp [hrows, he, Classification.stored_official hz1]
      · rw [List.map_cons, hcodes, List.map_cons, List.filter_cons_of_pos (by simpa using he)]
        simp [emitCode, codesOf, RL, parentNumber, hq]
    · have hoff := not_le.mpr (official_strictMono hz1 (lt_of_not_ge he))
      refine ⟨us, fun es => ?_, by simpa [he] using hrows, by simpa [he] using hcodes⟩
      rw [List.forIn_cons]
      simp only [upperStep, if_neg hoff, bind, Except.bind]
      exact hrun es


private theorem high_nodes (hl : 1 < l) (hb : p.initial[j]? = some b) :
    ((realNodes p.initial j).map Prod.snd).filter
      (fun x => decide (p.lastTop.row ≤ x.row)) = highPart p.lastTop.row b := by
  have he : (realNodes p.initial j).map Prod.snd = b.toList.tail := by
    apply List.ext_getElem?
    intro k
    simp [realNodes_getElem?, hb, List.getElem?_tail, Function.comp_def]
  have hv := WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid hb
  have hp : b.toList[0]? = some phantom := by simpa using hv.phantom
  have hlt : phantom.row < p.lastTop.row := by
    have hs := hv.size_ge_two
    have h1 := Array.getElem?_eq_getElem hs
    have h0 := hv.rows_strict _ _ _ _ hv.phantom h1 (by omega)
    rw [hv.bottom_row _ h1] at h0
    exact h0.trans (p.top_row_gt_one hl)
  rw [he, highPart]
  generalize b.toList = xs at hp ⊢
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases Option.some.inj hp
    simp [not_le.mpr hlt]

private theorem emits_split :
    emitsO (bucketOracles p) ctx (official p.lastTop.row) =
    Except.bind (lowerRun p ctx) fun vs =>
      forIn (realNodes ctx.source (Classification.upperColumn ctx)) vs.flatten
        (upperStep (official p.lastTop.row)) := by
  unfold emitsO
  dsimp only
  erw [show (forIn (lowerItems (official p.lastTop.row)) ([] : List Emit)
      (fun z acc => Except.bind (runItemO (bucketOracles p) ctx z.1 z.2)
        (fun v => Except.ok (ForInStep.yield (acc ++ v))))) =
        Except.bind (lowerRun p ctx) (fun vs => .ok vs.flatten) by
    rw [loop_lower]; rfl]
  cases lowerRun p ctx with
  | error _ => rfl
  | ok vs =>
    change (forIn (realNodes ctx.source (Classification.upperColumn ctx)) vs.flatten
      (upperStep (official p.lastTop.row)) >>= fun es => pure es) = _
    rw [bind_pure]
    rfl

/-- The two numerical lists for the items strictly below the old top. -/
def LowerMatches (τ : Row) (ctx : Context) (es : List Emit) (c : Column) : Prop :=
  0 :: es.map (fun e => stored e.row) = (lowPart τ c).map Cell.row ∧
  0 :: es.map (emitCode ctx) = codesOf id (lowPart τ c)

theorem bucket_iff_lower (hl : 1 < l) (hx : f.length < X)
    (hc : (p.spliceMountain hl m)[X]? = some c) :
    let ctx := ctxAt p.initial p.root.column f.length ((p.spliceMountain hl m).extract 0 X) X
    (∃ es, emitsO (bucketOracles p) ctx (official p.lastTop.row) = .ok es ∧ Matches ctx es c) ↔
    ∃ vs, lowerRun p ctx = .ok vs ∧ LowerMatches p.lastTop.row ctx vs.flatten c := by
  intro ctx
  obtain ⟨d,b,hb,hrow,hcode⟩ := high_copy hl hx hc
  have hs : ctx.width * ctx.block = d.shift := by
    rw [Nat.mul_comm]; exact local_block d
  have hj : ctx.x = d.j := by
    change X - ctx.width * ctx.block = _
    rw [hs]; have := d.dest; omega
  have hsrc : p.initial[Classification.upperColumn ctx]? = some b := by
    rw [Classification.upperColumn, hj]
    exact hb
  have hupper := loop_upper hl hsrc ctx _ (fun z hz => hz)
  dsimp only at hupper
  rw [high_nodes hl hsrc, hs] at hupper
  obtain ⟨us,hu,hru,hcu⟩ := hupper
  have hr : us.map (fun e => stored e.row) = (highPart p.lastTop.row c).map Cell.row :=
    hru.trans hrow.symm
  have hk : us.map (emitCode ctx) = codesOf id (highPart p.lastTop.row c) :=
    hcu.trans hcode.symm
  rw [emits_split]
  cases hlo : lowerRun p ctx with
  | error _ => simp [Except.bind]
  | ok vs =>
    have hv := WyPto.Mountain.ColumnCopyData.column_valid_of (p.spliceMountain_valid hl m) hc
    have hrun : forIn (realNodes ctx.source (Classification.upperColumn ctx))
        vs.flatten (upperStep (official p.lastTop.row)) = .ok (vs.flatten ++ us) := hu _
    simp only [Except.bind, hrun, Except.ok.injEq, exists_eq_left']
    unfold Matches LowerMatches parents
    rw [List.map_append, List.map_append, hr, hk, ← low_high hv p.lastTop.row,
      List.map_append, List.map_append, List.map_append]
    simp only [codesOf, ← List.cons_append, List.append_cancel_right_eq]

def HypLowerPairs : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v →
    ∀ (f : List Nat) (l : Nat), v.val = f ++ [l] → ∀ (hl : 1 < l)
      (p : Preparation f l) (m : Nat), 0 < m →
    let A := p.spliceMountain hl m
    ∀ X, f.length < X → ∀ c : Column, A[X]? = some c →
    let ctx := ctxAt p.initial p.root.column f.length (A.extract 0 X) X
    ∃ vs, lowerRun p ctx = .ok vs ∧ LowerMatches p.lastTop.row ctx vs.flatten c

theorem hypBucketPairs_iff_lower : HypBucketPairs ↔ HypLowerPairs := by
  constructor <;> intro h v hv f l he hl p m hm A X hx c hc
  · exact (bucket_iff_lower hl hx hc).mp (h v hv f l he hl p m hm X hx c hc)
  · exact (bucket_iff_lower hl hx hc).mpr (h v hv f l he hl p m hm X hx c hc)

end WyPto.Cmp

namespace WyPto.Chain
open WyPto.Cmp

theorem official_of_weak_of_lower_totals (hp : HypLowerPairs) (ht : HypRouteTotals)
    {v : OmegaY.Expansion.Dynamics.Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) :
    WyPto.Dyn.Generated v :=
  official_of_weak_of_bucket_totals (hypBucketPairs_iff_lower.mpr hp) ht hv

theorem omegaType_eq_weak_of_lower_totals (hp : HypLowerPairs) (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_bucket_totals (hypBucketPairs_iff_lower.mpr hp) ht

end WyPto.Chain

#print axioms WyPto.Cmp.hypBucketPairs_iff_lower
#print axioms WyPto.Chain.omegaType_eq_weak_of_lower_totals
