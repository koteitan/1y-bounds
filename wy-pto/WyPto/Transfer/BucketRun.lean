import WyPto.Transfer.MarkerBucket
import WyPto.Transfer.MarkerPairs

/-!
# Replacing the three marker tests throughout the item computation
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Chain

variable {f : List Nat} {l : Nat} {p : Preparation f l}
    {ctx : Context} {d : Nat} {it : Item}

theorem MarkerContext.children (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) :
    childItemsO mkOracles ctx (d+2) it = childItemsO (bucketOracles p) ctx (d+2) it := by
  have ha : mkOracles.asc ctx (topIn ctx.source ctx.rootColumn (d+2) it.source) =
      (bucketOracles p).asc ctx (topIn ctx.source ctx.rootColumn (d+2) it.source) := h.asc hit
  cases he : it.clean with
  | none => simp only [childItemsO, he, ha]
  | some C =>
    obtain ⟨m, x, hn, _⟩ := h.clean hit he
    simp only [childItemsO, he, ha, hn, pure_bind, (h.clean_queries hit he hn).2]

theorem MarkerContext.levelOne (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) 1 it) :
    levelOneO mkOracles ctx it = levelOneO (bucketOracles p) ctx it := by
  cases he : it.clean with
  | none => simp only [levelOneO, he]
  | some C =>
    obtain ⟨m, x, hn, _⟩ := h.clean hit he
    simp only [levelOneO, he, hn, (h.clean_queries hit he hn).1]

private theorem mapM_on {α β ε : Type} {a b : α → Except ε β}
    (xs : List α) (he : ∀ x ∈ xs, a x = b x) : xs.mapM a = xs.mapM b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, he x List.mem_cons_self,
      ih (fun y hy => he y (List.mem_cons_of_mem _ hy))]

theorem MarkerContext.item (h : MarkerContext p ctx) :
    ∀ d it, Reach ctx (official p.lastTop.row) d it →
      runItemO mkOracles ctx d it = runItemO (bucketOracles p) ctx d it
  | 0, _, _ => rfl
  | 1, _, hit => h.levelOne hit
  | d+2, it, hit => by
    rw [runItemO, runItemO, ← h.children hit]
    cases hc : childItemsO mkOracles ctx (d+2) it with
    | error _ => rfl
    | ok cs =>
      have he := mapM_on cs (fun c hm => h.item (d+1) c (.child hit hc hm))
      simp only [bind, Except.bind, he]

theorem MarkerContext.emits (h : MarkerContext p ctx) :
    emitsO mkOracles ctx (official p.lastTop.row) =
    emitsO (bucketOracles p) ctx (official p.lastTop.row) := by
  unfold emitsO
  dsimp only
  congr 1
  apply forIn_congr_mem
  rintro ⟨d,it⟩ hi b
  simp only
  rw [h.item d it (.base hi)]

theorem context_of_copy {X : Nat} {A : Mountain} {c : Column}
    (hl : 1 < l) (d : LocalCopy p A X c) (hX : X < A.size) :
    MarkerContext p (ctxAt p.initial p.root.column f.length (A.extract 0 X) X) := by
  have hs : p.initial.size - 1 = f.length := by simp [build_size p.initial_build]
  have ht : Top (f ++ [l]) p.initial p.lastTop p.root := by
    refine ⟨p.initial_build, by rw [hs]; exact p.initial_top, ?_, p.top_left, ?_⟩
    · exact fun h => (p.top_row_gt_one hl).ne'
        ((official_zero_iff (p.top_row_gt_one hl).le).mp h)
    · rw [hs]; exact p.root_before_last
  have hshift : (f.length-p.root.column)*blockOf p.root.column f.length X = d.shift := by
    rw [Nat.mul_comm, local_block d]
  have hd := d.dest
  have hj := d.right
  have hu := d.upper
  refine ⟨hl, rfl, ht, hs.symm, rfl, ?_, ?_, ?_⟩ <;>
    simp only [ctxAt, hshift, Array.size_extract] <;> omega

/-- Only the weak table and weak parent chain are used in this comparison. -/
def HypBucketPairs : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v →
    ∀ (f : List Nat) (l : Nat), v.val = f ++ [l] → ∀ (hl : 1 < l)
      (p : Preparation f l) (m : Nat), 0 < m →
    let A := p.spliceMountain hl m
    ∀ X, f.length < X → ∀ c : Column, A[X]? = some c →
    let ctx := ctxAt p.initial p.root.column f.length (A.extract 0 X) X
    ∃ es, emitsO (bucketOracles p) ctx (official p.lastTop.row) = .ok es ∧ Matches ctx es c

theorem hypRmkPairs_iff_bucket : HypRmkPairs ↔ HypBucketPairs := by
  constructor <;> intro h v hv f l he hl p m hm A X hx c hc
  all_goals
    obtain ⟨d⟩ := localCopy_of_splice p hl hx (fun _ _ => rfl) hc
    have hi := context_of_copy hl d (Array.getElem?_eq_some_iff.mp hc).1
    have hs := h v hv f l he hl p m hm X hx c hc
    dsimp only at hs ⊢
  · rwa [← hi.emits]
  · rwa [hi.emits]

end WyPto.Cmp

namespace WyPto.Chain

open WyPto.Cmp

theorem official_of_weak_of_bucket_totals (hp : HypBucketPairs) (ht : HypRouteTotals)
    {v : OmegaY.Expansion.Dynamics.Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) :
    WyPto.Dyn.Generated v :=
  official_of_weak_of_pairs_totals (hypRmkPairs_iff_bucket.mpr hp) ht hv

theorem omegaType_eq_weak_of_bucket_totals (hp : HypBucketPairs) (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_pairs_totals (hypRmkPairs_iff_bucket.mpr hp) ht

end WyPto.Chain

#print axioms WyPto.Cmp.MarkerContext.emits
#print axioms WyPto.Cmp.hypRmkPairs_iff_bucket
#print axioms WyPto.Chain.official_of_weak_of_bucket_totals
#print axioms WyPto.Chain.omegaType_eq_weak_of_bucket_totals
